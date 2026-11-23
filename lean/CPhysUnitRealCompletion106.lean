import CPhysData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysUnitRealCompletion106
theorem real48_completion_identity
    (c : ℝ) (hc : 0 < c)
    (S Sp : Matrix (Fin 48) (Fin 48) ℝ)
    (hS : S.transpose = S) (u d : Fin 48 → ℝ) :
    c * (∑ i : Fin 48, (d i + c⁻¹ * (S.mulVec u) i)^2) +
      (∑ i : Fin 48, u i * ((Sp - c⁻¹ • (S * S)).mulVec u) i) -
      (2 * (∑ i : Fin 48, d i * (S.mulVec u) i) +
        (∑ i : Fin 48, u i * (Sp.mulVec u) i)) =
      c * (∑ i : Fin 48, (d i)^2) := by
  have hvec : Matrix.vecMul u S = S.mulVec u := by
    simpa only [hS] using (Matrix.vecMul_transpose S u)
  have hsq : (∑ i : Fin 48, (S.mulVec u i)^2) =
      ∑ i : Fin 48, u i * ((S * S).mulVec u) i := by
    calc
      _ = dotProduct (S.mulVec u) (S.mulVec u) := by
        simp only [dotProduct, pow_two]
      _ = dotProduct u ((S * S).mulVec u) := by
        conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
      _ = _ := rfl
  have hres : (∑ i : Fin 48, u i * ((Sp - c⁻¹ • (S * S)).mulVec u) i) =
      (∑ i : Fin 48, u i * (Sp.mulVec u) i) -
        c⁻¹ * (∑ i : Fin 48, (S.mulVec u i)^2) := by
    change dotProduct u ((Sp - c⁻¹ • (S * S)).mulVec u) = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change (∑ i : Fin 48, u i * (Sp.mulVec u) i) -
      c⁻¹ * (∑ i : Fin 48, u i * ((S * S).mulVec u) i) = _
    rw [hsq]
  have hscalar (x y : ℝ) :
      c * (x + c⁻¹ * y)^2 = c * x^2 + 2 * (x * y) + c⁻¹ * y^2 := by
    field_simp [ne_of_gt hc]
    <;> ring
  have hexpand : c * (∑ i : Fin 48, (d i + c⁻¹ * (S.mulVec u) i)^2) =
      c * (∑ i : Fin 48, (d i)^2) +
        2 * (∑ i : Fin 48, d i * (S.mulVec u) i) +
        c⁻¹ * (∑ i : Fin 48, (S.mulVec u i)^2) := by
    rw [Finset.mul_sum]
    simp_rw [hscalar]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand, hres]
  ring
end CPhysUnitRealCompletion106
