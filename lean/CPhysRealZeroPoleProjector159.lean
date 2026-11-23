import CPhysUnitLambda145
import CPhysFrame007
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysRealZeroPoleProjector159
open KWCPhys363
open Polynomial

-- `Polynomial.X` is written in full: `KWCPhys363.X` is an unrelated literal matrix.

/-- The literal annihilator of `G` (accepted supplier `CPhysUnitLambda145.G_annihilator`),
as a real polynomial. -/
noncomputable def annPoly : ℝ[X] := (Polynomial.X : ℝ[X]) ^ 5 + (5 : ℝ) • (Polynomial.X : ℝ[X]) ^ 3 + (4 : ℝ) • (Polynomial.X : ℝ[X])

theorem aeval_annPoly : aeval G annPoly = 0 := by
  simp only [annPoly, map_add, map_pow, map_smul, aeval_X]
  exact CPhysUnitLambda145.G_annihilator

/-- Every polynomial multiple of the annihilator vanishes at the literal `G`. -/
theorem aeval_eq_zero_of_eq_mul (p q : ℝ[X]) (h : p = q * annPoly) : aeval G p = 0 := by
  rw [h, map_mul, aeval_annPoly, mul_zero]

/-- The polynomial projector `P0 = (G² + I)(G² + 4I)/4`, written exactly as in the statement. -/
noncomputable def P0lit : Mat24 :=
  (1 / 4 : ℝ) • ((G * G + (1 : Mat24)) * (G * G + (4 : ℝ) • (1 : Mat24)))

noncomputable def p0Poly : ℝ[X] :=
  (1 / 4 : ℝ) • (((Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X]) + (1 : ℝ[X])) * ((Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X]) + (4 : ℝ) • (1 : ℝ[X])))

theorem aeval_p0Poly : aeval G p0Poly = P0lit := by
  simp only [p0Poly, P0lit, map_smul, map_mul, map_add, map_one, aeval_X]

theorem P0_transpose : P0lit.transpose = P0lit := by
  have hz : aeval G
      ((1 / 4 : ℝ) • ((-(Polynomial.X : ℝ[X]) * -(Polynomial.X : ℝ[X]) + (4 : ℝ) • (1 : ℝ[X])) * (-(Polynomial.X : ℝ[X]) * -(Polynomial.X : ℝ[X]) + (1 : ℝ[X]))) - p0Poly) = 0 :=
    aeval_eq_zero_of_eq_mul _ 0 (by
      apply Polynomial.funext; intro x
      simp only [p0Poly, annPoly, eval_sub, smul_eq_C_mul, eval_C, eval_mul, eval_add, eval_neg, eval_X,
        eval_one, eval_pow, eval_zero, smul_eq_mul]
      ring)
  rw [map_sub, aeval_p0Poly, sub_eq_zero] at hz
  simp only [map_smul, map_mul, map_add, map_one, map_neg, aeval_X] at hz
  have ht : P0lit.transpose =
      (1 / 4 : ℝ) • ((-G * -G + (4 : ℝ) • (1 : Mat24)) * (-G * -G + (1 : Mat24))) := by
    simp only [P0lit, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_add,
      Matrix.transpose_one, KWCPhysFrame007.G_skew]
  rw [ht]
  exact hz

theorem P0_idempotent : P0lit * P0lit = P0lit := by
  have hz : aeval G (p0Poly * p0Poly - p0Poly) = 0 :=
    aeval_eq_zero_of_eq_mul _ ((1 / 16 : ℝ) • ((Polynomial.X : ℝ[X]) * ((Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X]) + (5 : ℝ) • (1 : ℝ[X])))) (by
      apply Polynomial.funext; intro x
      simp only [p0Poly, annPoly, eval_sub, smul_eq_C_mul, eval_C, eval_mul, eval_add, eval_X,
        eval_one, eval_pow, smul_eq_mul]
      ring)
  rw [map_sub, map_mul, aeval_p0Poly, sub_eq_zero] at hz
  exact hz

theorem G_mul_P0 : G * P0lit = 0 := by
  have hz : aeval G ((Polynomial.X : ℝ[X]) * p0Poly) = 0 :=
    aeval_eq_zero_of_eq_mul _ ((1 / 4 : ℝ) • (1 : ℝ[X])) (by
      apply Polynomial.funext; intro x
      simp only [p0Poly, annPoly, smul_eq_C_mul, eval_C, eval_mul, eval_add, eval_X,
        eval_one, eval_pow, smul_eq_mul]
      ring)
  rw [map_mul, aeval_p0Poly, aeval_X] at hz
  exact hz

/-- `P0 - I` factors through `G`: `P0 = I + S G` with `S = (G³ + 5G)/4`. -/
theorem P0_factor :
    P0lit = (1 : Mat24) + ((1 / 4 : ℝ) • (G * G * G + (5 : ℝ) • G)) * G := by
  have hz : aeval G
      (p0Poly - ((1 : ℝ[X]) + ((1 / 4 : ℝ) • ((Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X]) + (5 : ℝ) • (Polynomial.X : ℝ[X]))) * (Polynomial.X : ℝ[X]))) = 0 :=
    aeval_eq_zero_of_eq_mul _ 0 (by
      apply Polynomial.funext; intro x
      simp only [p0Poly, annPoly, eval_sub, smul_eq_C_mul, eval_C, eval_mul, eval_add, eval_X,
        eval_one, eval_pow, eval_zero, smul_eq_mul]
      ring)
  rw [map_sub, aeval_p0Poly, sub_eq_zero] at hz
  simpa only [map_smul, map_mul, map_add, map_one, aeval_X] using hz

theorem P0_fixes_kernel (r : R24) (hr : G.mulVec r = 0) : P0lit.mulVec r = r := by
  rw [P0_factor, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hr,
    Matrix.mulVec_zero, add_zero]

/-- Sum of squares of a matrix image as a quadratic form. -/
theorem sum_sq_mulVec (A : Mat24) (r : R24) :
    (∑ i : Fin 24, (A.mulVec r i) ^ 2) = r ⬝ᵥ ((A.transpose * A).mulVec r) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

/-- The exact finite quadratic identity behind the gap, at matrix level. -/
theorem gap_matrix :
    G.transpose * G - ((1 : Mat24) - P0lit).transpose * ((1 : Mat24) - P0lit) =
      (1 / 12 : ℝ) • ((G * (G * G + (1 : Mat24))).transpose * (G * (G * G + (1 : Mat24)))) := by
  have hz : aeval G
      (-(Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X]) - ((1 : ℝ[X]) - p0Poly) * ((1 : ℝ[X]) - p0Poly) -
        (1 / 12 : ℝ) • (((-(Polynomial.X : ℝ[X]) * -(Polynomial.X : ℝ[X]) + (1 : ℝ[X])) * -(Polynomial.X : ℝ[X])) * ((Polynomial.X : ℝ[X]) * ((Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X]) + (1 : ℝ[X]))))) = 0 :=
    aeval_eq_zero_of_eq_mul _ ((-1 / 48 : ℝ) • ((Polynomial.X : ℝ[X]) * ((3 : ℝ) • ((Polynomial.X : ℝ[X]) * (Polynomial.X : ℝ[X])) + (11 : ℝ) • (1 : ℝ[X])))) (by
      apply Polynomial.funext; intro x
      simp only [p0Poly, annPoly, eval_sub, smul_eq_C_mul, eval_C, eval_mul, eval_add, eval_neg, eval_X,
        eval_one, eval_pow, smul_eq_mul]
      ring)
  simp only [map_sub, map_smul, map_mul, map_add, map_one, map_neg, aeval_X,
    aeval_p0Poly] at hz
  rw [sub_eq_zero] at hz
  rw [Matrix.transpose_sub, Matrix.transpose_one, P0_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one,
    KWCPhysFrame007.G_skew]
  exact hz

theorem literal_zero_pole_projector :
    let P0 : Mat24 := (1 / 4 : ℝ) •
      ((G * G + (1 : Mat24)) * (G * G + (4 : ℝ) • (1 : Mat24)))
    P0.transpose = P0 ∧ P0 * P0 = P0 ∧ G * P0 = 0 ∧
      (∀ r : R24, G.mulVec r = 0 → P0.mulVec r = r) :=
  ⟨P0_transpose, P0_idempotent, G_mul_P0, P0_fixes_kernel⟩

theorem literal_zero_pole_projector_gap (r : R24) :
    let P0 : Mat24 := (1 / 4 : ℝ) •
      ((G * G + (1 : Mat24)) * (G * G + (4 : ℝ) • (1 : Mat24)))
    let P1 : Mat24 := (1 : Mat24) - P0
    (∑ i : Fin 24, (G.mulVec r i) ^ 2) -
        (∑ i : Fin 24, (P1.mulVec r i) ^ 2) =
      (1 / 12 : ℝ) *
        (∑ i : Fin 24, ((G * (G * G + (1 : Mat24))).mulVec r i) ^ 2) ∧
      (∑ i : Fin 24, (P1.mulVec r i) ^ 2) ≤
        (∑ i : Fin 24, (G.mulVec r i) ^ 2) := by
  intro P0 P1
  have hid : (∑ i : Fin 24, (G.mulVec r i) ^ 2) -
        (∑ i : Fin 24, (P1.mulVec r i) ^ 2) =
      (1 / 12 : ℝ) *
        (∑ i : Fin 24, ((G * (G * G + (1 : Mat24))).mulVec r i) ^ 2) := by
    rw [sum_sq_mulVec G, sum_sq_mulVec P1, sum_sq_mulVec (G * (G * G + (1 : Mat24))),
      ← dotProduct_sub, ← Matrix.sub_mulVec]
    have h := gap_matrix
    change G.transpose * G - P1.transpose * P1 = _ at h
    rw [h, Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ (1 / 12 : ℝ) *
      (∑ i : Fin 24, ((G * (G * G + (1 : Mat24))).mulVec r i) ^ 2) := by positivity
  linarith

end CPhysRealZeroPoleProjector159
