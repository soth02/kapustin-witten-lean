import CPhysRodriguesExponential057
import CPhysFrame007

set_option autoImplicit false

namespace CPhysFramePeriodicity057
open KWCPhys363

/-- The literal slot and fibre generators commute, with no new premise. -/
theorem slot_fibre_commute : Commute (G - L) L := by
  show (G - L) * L = L * (G - L)
  rw [sub_mul, mul_sub, KWCPhysFrame007.G_L_commute]

/-- Factorization uses the original exponential and literal generators. -/
theorem U_factor (theta : Real) :
    U theta = NormedSpace.exp Real (theta • (G - L)) *
      NormedSpace.exp Real (theta • L) := by
  letI : SeminormedRing Mat24 := Matrix.linftyOpSemiNormedRing
  letI : NormedRing Mat24 := Matrix.linftyOpNormedRing
  letI : NormedAlgebra Real Mat24 := Matrix.linftyOpNormedAlgebra
  have h : theta • G = theta • (G - L) + theta • L := by
    rw [smul_sub, sub_add_cancel]
  rw [U, h, NormedSpace.exp_add_of_commute
    ((slot_fibre_commute.smul_left theta).smul_right theta)]

theorem U_two_pi : U (2 * Real.pi) = (1 : Mat24) := by
  rw [U_factor, CPhysRodriguesExponential057.slot_factor_exp,
    CPhysRodriguesExponential057.fibre_factor_exp]
  simp only [Real.sin_two_pi, Real.cos_two_pi, sub_self, zero_smul,
    add_zero, one_mul]

/-- Addition law of the literal one-parameter frame. -/
theorem U_add (alpha beta : Real) : U (alpha + beta) = U alpha * U beta := by
  letI : SeminormedRing Mat24 := Matrix.linftyOpSemiNormedRing
  letI : NormedRing Mat24 := Matrix.linftyOpNormedRing
  letI : NormedAlgebra Real Mat24 := Matrix.linftyOpNormedAlgebra
  unfold U
  rw [add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl G).smul_left alpha).smul_right beta)]

theorem U_periodic : Function.Periodic U (2 * Real.pi) := by
  intro alpha
  rw [U_add, U_two_pi, mul_one]

end CPhysFramePeriodicity057
