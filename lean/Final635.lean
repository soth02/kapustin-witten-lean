import S4d635

set_option autoImplicit false
noncomputable section
namespace KWNewtonCutoff635
open KWP7Ball459 KWNewtonCutoff618

/-- The 618 step `HasFDerivAt (newton f) (newtonGrad0 f) 0`, now proved. -/
theorem newtonDerivAtZero : NewtonDerivAtZeroProp := step_of_h1 binder_h1

/-- Clause (a) of `NewtonPotentialProp`, no binder. -/
theorem clause_a (f : Space → ℝ) (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) :
    DifferentiableAt ℝ (newton f) 0 :=
  clause_a_of_step newtonDerivAtZero f M0 M2 hd

/-- Clause (d) of `NewtonPotentialProp`, conditional on exactly the named Prop `VolBallProp`. -/
theorem clause_d (hV : VolBallProp) (f : Space → ℝ) (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) :
    ‖fderiv ℝ (newton f) 0‖ ≤ M2 :=
  clause_d_of_step_vol newtonDerivAtZero hV f M0 M2 hd

end KWNewtonCutoff635
