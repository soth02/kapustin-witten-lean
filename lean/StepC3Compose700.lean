import StepC3SeamAppCoherent690
import StepC3InteriorAssembly411
import StepC3InteriorPotentialL2404

/-! ENERGY-STEPC3-COMPOSITION-ON-PATH-P-700-Lean: Step C3 for every valid scalar datum, by applying the accepted
seam theorem `stepC3_of_pInt` (690, re-admitted by review 696) to the accepted interior assembly 411 (692) fed by the
accepted L2 potential bound 404 (689/694), all on the 699-reviewed path P. No new mathematics. -/

set_option autoImplicit false

namespace KWStepC3Compose700

/-- Step C3 from `ValidData` and `ScalarData`: `P_int` at every seam radius is supplied by 411 from 404's bound. -/
theorem stepC3_of_scalarData (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  KWStepC3SeamAppCoherent690.stepC3_of_pInt d hd hs fun R0 =>
    StepC3InteriorAssembly411.p_int_of_potential_bound d (KWEnergyStepC3S12Seam287.seamR d R0)
      (KWEnergyStepC3S12Seam287.seamR_nonneg d hd R0)
      (fun h hh => StepC3InteriorPotentialL2404.lower_bound d hs.1 (KWEnergyStepC3S12Seam287.seamR d R0) h
        (KWEnergyStepC3S12Seam287.seamR_nonneg d hd R0) hh)

end KWStepC3Compose700
