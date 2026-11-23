import CPhysRotationCubics055
import CPhysData
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
namespace CPhysRodriguesExponential057
open KWCPhys363

/-- The finite polynomial has the same initial value and right ODE as the exponential. -/
theorem cubic_exp (X : Mat24) (h : X ^ 3 = -X) (theta : Real) :
    NormedSpace.exp Real (theta • X) =
      (1 : Mat24) + Real.sin theta • X + (1 - Real.cos theta) • X ^ 2 := by
  letI : SeminormedRing Mat24 := Matrix.linftyOpSemiNormedRing
  letI : NormedRing Mat24 := Matrix.linftyOpNormedRing
  letI : NormedAlgebra Real Mat24 := Matrix.linftyOpNormedAlgebra
  let P : Real → Mat24 := fun t => 1 + Real.sin t • X + (1 - Real.cos t) • X ^ 2
  have hP (t : Real) : HasDerivAt P (P t * X) t := by
    have hd := ((Real.hasDerivAt_sin t).smul_const X).const_add (1 : Mat24)
    have hd2 := ((hasDerivAt_const t (1 : Real)).sub (Real.hasDerivAt_cos t)).smul_const (X ^ 2)
    have ha : P t * X = Real.cos t • X + Real.sin t • X ^ 2 := by
      dsimp [P]
      rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc,
        show X * X = X ^ 2 from (pow_two X).symm,
        show X ^ 2 * X = X ^ 3 from (pow_succ X 2).symm, h]
      simp only [smul_neg, sub_smul, one_smul]
      abel
    rw [ha]
    simpa only [zero_sub, neg_neg] using hd.add hd2
  let Q : Real → Mat24 := fun t => P t * NormedSpace.exp Real (t • (-X))
  have hQ (t : Real) : HasDerivAt Q 0 t := by
    have hd := (hP t).mul (hasDerivAt_exp_smul_const' (-X) t)
    simpa only [mul_assoc, neg_mul, mul_neg, add_neg_cancel] using hd
  have hconst : Q theta = 1 := by
    have hc := is_const_of_deriv_eq_zero (fun t => (hQ t).differentiableAt)
      (fun t => (hQ t).deriv) theta 0
    simpa [Q, P, NormedSpace.exp_zero] using hc
  have hinv : NormedSpace.exp Real (theta • (-X)) *
      NormedSpace.exp Real (theta • X) = 1 := by
    have hcomm : Commute (theta • (-X)) (theta • X) := by
      simpa only [smul_neg, neg_smul] using
        (((Commute.refl X).smul_left (-theta)).smul_right theta)
    rw [← NormedSpace.exp_add_of_commute
      hcomm]
    simp [smul_neg, neg_smul, NormedSpace.exp_zero]
  have hc := congrArg (fun Z : Mat24 => Z * NormedSpace.exp Real (theta • X)) hconst
  dsimp [Q] at hc
  rw [mul_assoc, hinv, mul_one, one_mul] at hc
  exact hc.symm

theorem slot_factor_exp (theta : Real) :
    NormedSpace.exp Real (theta • (KWCPhys363.G - KWCPhys363.L)) =
      (1 : KWCPhys363.Mat24) +
        Real.sin theta • (KWCPhys363.G - KWCPhys363.L) +
        (1 - Real.cos theta) • (KWCPhys363.G - KWCPhys363.L) ^ 2 :=
  cubic_exp _ CPhysRotationCubics055.slot_factor_cube theta

theorem fibre_factor_exp (theta : Real) :
    NormedSpace.exp Real (theta • KWCPhys363.L) =
      (1 : KWCPhys363.Mat24) +
        Real.sin theta • KWCPhys363.L +
        (1 - Real.cos theta) • KWCPhys363.L ^ 2 :=
  cubic_exp _ CPhysRotationCubics055.fibre_factor_cube theta

end CPhysRodriguesExponential057
