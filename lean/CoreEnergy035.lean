/-
CoreEnergy035 — CORE-E-Lean.  Specialize the accepted unconditional full-field energy sign
(034, `KWFullEnergy034.actual_full_energy034`) through the accepted conditional diagonal bridge
(112, `KWCoreConditional112.core_of_full`) to the literal frozen core target
`KWAngularCoreEnergy.CoreEnergyNonneg` (022 EnergyInterface:42-43).

Two accepted Lean suppliers only.  The written 110 binding fixes the statement and shape and is
not cited by the proof term.  No new mathematics: this is one function application.
-/
import CoreConditional112
import FullEnergy034

set_option autoImplicit false

namespace KWCoreEnergy035

/-- **CORE-E-Lean.** The literal frozen core-energy predicate, with no premise:
every original `v : SliceCorrection`, `hv : SliceCore v`, `r : ℝ`, `hr : 0 < r` satisfies
`0 ≤ KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hr)`. -/
theorem actual_core_energy035 : KWAngularCoreEnergy.CoreEnergyNonneg :=
  KWCoreConditional112.core_of_full KWFullEnergy034.actual_full_energy034

end KWCoreEnergy035
