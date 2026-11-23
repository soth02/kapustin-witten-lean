import Input2LocalKnotMassGlobalImporter324
import Input2GlobalKnotMassDiagonal208

set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258

namespace Input2LocalKnotMassDiagonal325

theorem diagonal_of_local_knot_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (rho : ℝ) (hrho : 0 < rho)
    (hlocal_plus : IntegrableOn (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))
      {x : X3 |
        0 < Real.sqrt ((x 0 - d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 - d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2} muX)
    (hlocal_minus : IntegrableOn (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 + d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))
      {x : X3 |
        0 < Real.sqrt ((x 0 + d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 + d.a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2} muX) :
    @Inner.inner ℂ (Carrier muX) _
      ((LinearPMap.adjoint (KWHx644.T_d d hs.1)) u) (u : Carrier muX) =
    @Inner.inner ℂ (Carrier muX) _
      (u : Carrier muX) ((LinearPMap.adjoint (KWHx644.T_d d hs.1)) u) := by
  obtain ⟨hmass_plus, hmass_minus⟩ :=
    Input2LocalKnotMassGlobalImporter324.integrable_knot_mass_pair (u : Carrier muX) d.a rho hrho
      hlocal_plus hlocal_minus
  exact Input2GlobalKnotMassDiagonal208.global_diagonal_of_knot_mass d hs u hmass_plus hmass_minus

end Input2LocalKnotMassDiagonal325
