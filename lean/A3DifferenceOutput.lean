import A3OutputL2

noncomputable section
namespace KWA3DifferenceOutput

/-- The forcing cancels before integrability is asserted. Both quadratic
values and the linear perturbation keep their literal signs. -/
def differenceOutput {E : Type*} [AddCommGroup E] (d qu qv : E) : E :=
  -d - (qu - qv)

theorem differenceOutput_apply {E : Type*} [AddCommGroup E] (d qu qv : E) :
    differenceOutput d qu qv = -d - (qu - qv) := rfl

/-- Numerical controls for the expression used in the actual graph pair. -/
theorem linear_sign_fixture : differenceOutput (2 : ℝ) 0 0 = -2 := by
  norm_num [differenceOutput]

theorem retained_second_quadratic_fixture : differenceOutput (0 : ℝ) 4 1 = -3 := by
  norm_num [differenceOutput]

end KWA3DifferenceOutput
