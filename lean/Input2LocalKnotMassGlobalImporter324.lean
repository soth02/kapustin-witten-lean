import Input2LocalKnotMassGlobal324

set_option autoImplicit false

open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal

namespace Input2LocalKnotMassGlobalImporter324

/-- Exact arbitrary-argument importer: the whole `g, c, rho, hrho, hlocal` telescope,
both unchanged conclusions. -/
theorem global_inverse_radius_of_local
    (g : Carrier muX) (c rho : ℝ) (hrho : 0 < rho)
    (hlocal : IntegrableOn (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))
      {x : X3 |
        0 < Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2} muX) :
    Integrable (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX ∧
    (∫ x : X3,
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∂muX) ≤
      (∫ x in {x : X3 |
        0 < Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2},
        ‖(g : X3 → CValue) x‖ ^ 2 /
          Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∂muX) +
      (2 / rho) * ‖g‖ ^ 2 :=
  Input2LocalKnotMassGlobal324.global_inverse_radius_of_local g c rho hrho hlocal

/-- Integrable projection in the literal shapes of the 868 mass hypotheses
`(x 0 - a)` (868 `hmass_plus`) and `(x 0 + a)` (868 `hmass_minus`, the export at `c = -a`).  Reference
shape only; no 868 module is imported. -/
theorem integrable_knot_mass_pair
    (g : Carrier muX) (a rho : ℝ) (hrho : 0 < rho)
    (hlocal_plus : IntegrableOn (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))
      {x : X3 |
        0 < Real.sqrt ((x 0 - a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 - a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2} muX)
    (hlocal_minus : IntegrableOn (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 + a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2))
      {x : X3 |
        0 < Real.sqrt ((x 0 + a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 + a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2} muX) :
    Integrable (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX ∧
    Integrable (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 + a) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX := by
  refine ⟨(global_inverse_radius_of_local g a rho hrho hlocal_plus).1, ?_⟩
  have h := (global_inverse_radius_of_local g (-a) rho hrho
    (by simpa only [sub_neg_eq_add] using hlocal_minus)).1
  simpa only [sub_neg_eq_add] using h

end Input2LocalKnotMassGlobalImporter324
