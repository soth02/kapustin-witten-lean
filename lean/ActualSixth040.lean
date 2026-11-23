/-
Packet 040, parent integration: the UNCONDITIONAL one-sixth finite bound.

`KWFinite038.sixthTarget_of_spectralLowerBound` had exactly one open hypothesis,

    hLow : ∀ n, ‖n‖ = 1 → ∀ z, muMinus (n 2) * ‖z‖² ≤ ‖M n z‖².

`BlockRelations040` + `ActualCubic040` prove `quadRemainder040` (D1) for the literal accepted
`KWSingular035.M`, and `Th_symm`/`Th_invol` show `Θ` is a self-adjoint involution.
`NormFromCubic040` turns exactly those three facts into `hLow` by Cauchy-Schwarz, with no
spectral theory, no PSD predicate and no remaining premise.

`actualSixth040` below therefore carries NO hypothesis at all.
-/
import ActualCubic040
import NormFromCubic040

set_option autoImplicit false

namespace KWSixth040

open KWPhysPolar KWValueCarrier KWAngularOperator KWSingular035

/-- **The `hLow` input of packet 038, now a theorem.** -/
theorem actualLowerBound040 :
    ∀ n : E3, ‖n‖ = 1 → ∀ z : ValueVec,
      KWFinite038.muMinus (n 2) * ‖z‖ ^ 2 ≤ ‖M n z‖ ^ 2 :=
  fun n hn z =>
    KWNorm040A.hLow_of_quadRemainder KWBlock040.Th KWBlock040.Th_symm KWBlock040.Th_invol
      KWBlock040.quadRemainder040 n hn z

/-- **`KWFinite038.SixthTarget` holds unconditionally for the literal accepted operators.** -/
theorem actualSixth040 : KWFinite038.SixthTarget :=
  KWNorm040A.sixthTarget_of_quadRemainder KWBlock040.Th KWBlock040.Th_symm KWBlock040.Th_invol
    KWBlock040.quadRemainder040

/-- The frozen cubic, restated here so one module carries both capstones. -/
theorem actualCubicTarget040 : KWCubic038A.CubicTarget := KWBlock040.actualCubic040

end KWSixth040

#print axioms KWSixth040.actualLowerBound040
#print axioms KWSixth040.actualSixth040
#print axioms KWSixth040.actualCubicTarget040
