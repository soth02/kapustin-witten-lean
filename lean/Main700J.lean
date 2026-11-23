import Main685J
import Assembly496

set_option autoImplicit false

namespace KWS10Repair700

/-- Guarded S10. The accepted ball theorem fills the only P7Ball slot of 496.
The data guards, F405 existence and T5Higgs are inherited residuals. -/
theorem P_knot_from_685 (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ KWEnergyStepC3F012Drop420.F405 d M)
    (h5 : KWEnergyStepC3PT392Bridge416.T5Higgs d) :
    KWEnergyStepC3S10Lean298.P_knot d :=
  KWAssembly496.P_knot_of_ball_F405 KWP7Ball685.p7Ball_r1 d hd hs hM h5

end KWS10Repair700
