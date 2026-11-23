import Input2LowQCalculus1654
import Input2LowQScalDiag626
import Input2LowQScalOff626
import Input2LowQScalCont626
import Input2B4ShiftGen601
import Input2B4ShiftEntries601
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false
open scoped InnerProductSpace BigOperators
namespace Input2LowQFam624

theorem low_fam_Q (k : ℝ) :
    ∃ Q Qp : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4),
      (∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)), Q b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, (((!![(k-2)*b-Real.sqrt (1 - b ^ 2)^2/(2*b), Real.sqrt 2*Real.sqrt (1 - b ^ 2)^3/b, Real.sqrt (1 - b ^ 2)*(k+1/2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2;
          Real.sqrt 2*Real.sqrt (1 - b ^ 2)^3/b, (k-1)*b+Real.sqrt (1 - b ^ 2)^2/(2*b), -Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2, Real.sqrt (1 - b ^ 2)*(k-1/2);
          Real.sqrt (1 - b ^ 2)*(k+1/2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2, -(k-1)*b+3*Real.sqrt (1 - b ^ 2)^2/(2*b), -Real.sqrt 2*Real.sqrt (1 - b ^ 2)^3/b;
          -Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2, Real.sqrt (1 - b ^ 2)*(k-1/2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2)^3/b, -k*b+Real.sqrt (1 - b ^ 2)^2/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * x j)) ∧
      (∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)), Qp b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, (((!![k-3/2+1/(2*b^2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2)*(2*b^2+1)/b^2, -(b/Real.sqrt (1 - b ^ 2))*(k+1/2), 2*Real.sqrt 2*b;
          -Real.sqrt 2*Real.sqrt (1 - b ^ 2)*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*Real.sqrt 2*b, -(b/Real.sqrt (1 - b ^ 2))*(k-1/2);
          -(b/Real.sqrt (1 - b ^ 2))*(k+1/2), 2*Real.sqrt 2*b, -k-1/2-3/(2*b^2), Real.sqrt 2*Real.sqrt (1 - b ^ 2)*(2*b^2+1)/b^2;
          2*Real.sqrt 2*b, -(b/Real.sqrt (1 - b ^ 2))*(k-1/2), Real.sqrt 2*Real.sqrt (1 - b ^ 2)*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * x j)) ∧
      ContinuousOn Qp (Set.Ioo 0 1) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (Qp b) b) ∧
      (∀ (b : ℝ) (x y : EuclideanSpace ℂ (Fin 4)), (⟪Q b x, y⟫_ℂ).re = (⟪x, Q b y⟫_ℂ).re) := by
  exact Input2LowQCalculus1654.low_Q k (Real.sqrt 2)

end Input2LowQFam624
