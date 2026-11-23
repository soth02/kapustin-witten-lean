import KerRealE1Clifford922
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace KerRealE1SymbolBridge924

open scoped Matrix

abbrev Z := Fin 3 → ℝ
abbrev E := EuclideanSpace ℝ (Fin 4)
noncomputable def coordDeriv (b : Z → ℝ) (z : Z) (j : Fin 3) : ℝ :=
  deriv (fun s => b (Function.update z j s)) (z j)
noncomputable def dvec (F : Z → E) (z : Z) (j : Fin 3) : E :=
  (WithLp.equiv 2 _).symm (fun k => coordDeriv (fun q => F q k) z j)
noncomputable def principal (F : Z → E) (z : Z) : E :=
  (WithLp.equiv 2 _).symm ![
    coordDeriv (fun q => F q 0) z 0 + coordDeriv (fun q => F q 1) z 1 + coordDeriv (fun q => F q 2) z 2,
    coordDeriv (fun q => F q 0) z 1 - coordDeriv (fun q => F q 1) z 0 - coordDeriv (fun q => F q 3) z 2,
    coordDeriv (fun q => F q 1) z 2 - coordDeriv (fun q => F q 2) z 1 - coordDeriv (fun q => F q 3) z 0,
    coordDeriv (fun q => F q 0) z 2 - coordDeriv (fun q => F q 2) z 0 + coordDeriv (fun q => F q 3) z 1]
noncomputable def symbolMatrix (xi : Fin 3 → ℝ) : KerRealE1Clifford922.Mat :=
  ∑ j : Fin 3, xi j • KerRealE1Clifford922.A j
noncomputable def symbol (xi : Fin 3 → ℝ) : E →ₗ[ℝ] E :=
  Matrix.toEuclideanLin (symbolMatrix xi)
noncomputable def transposeSymbol (xi : Fin 3 → ℝ) : E →ₗ[ℝ] E :=
  Matrix.toEuclideanLin (symbolMatrix xi).transpose
noncomputable def symbolCLM (xi : Fin 3 → ℝ) : E →L[ℝ] E :=
  (symbol xi).toContinuousLinearMap

private theorem gram_of_table (B : Fin 3 → KerRealE1Clifford922.Mat)
    (h : ∀ i j : Fin 3, (B i).transpose * B j + (B j).transpose * B i =
      if i = j then (2 : ℝ) • (1 : KerRealE1Clifford922.Mat) else 0)
    (xi : Fin 3 → ℝ) :
    (∑ j : Fin 3, xi j • B j).transpose * (∑ j : Fin 3, xi j • B j) =
      (∑ j : Fin 3, (xi j)^2) • (1 : KerRealE1Clifford922.Mat) := by
  ext r c
  have h00 := congrArg (fun M : KerRealE1Clifford922.Mat => M r c) (h 0 0)
  have h11 := congrArg (fun M : KerRealE1Clifford922.Mat => M r c) (h 1 1)
  have h22 := congrArg (fun M : KerRealE1Clifford922.Mat => M r c) (h 2 2)
  have h01 := congrArg (fun M : KerRealE1Clifford922.Mat => M r c) (h 0 1)
  have h02 := congrArg (fun M : KerRealE1Clifford922.Mat => M r c) (h 0 2)
  have h12 := congrArg (fun M : KerRealE1Clifford922.Mat => M r c) (h 1 2)
  norm_num [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, Fin.ext_iff] at h00 h11 h22 h01 h02 h12
  simp only [Fin.sum_univ_three,
    Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (xi 0)^2 / 2 * h00 + (xi 1)^2 / 2 * h11 +
    (xi 2)^2 / 2 * h22 + (xi 0 * xi 1) * h01 +
    (xi 0 * xi 2) * h02 + (xi 1 * xi 2) * h12

/-- The imported left table, extended from coefficients to the SAME symbol. -/
theorem symbol_gram (xi : Fin 3 → ℝ) :
    (symbolMatrix xi).transpose * symbolMatrix xi =
      (∑ j : Fin 3, (xi j)^2) • (1 : KerRealE1Clifford922.Mat) :=
  gram_of_table KerRealE1Clifford922.A KerRealE1Clifford922.clifford_left xi

/-- The imported right table supplies the transposed action, including xi=0. -/
theorem transpose_symbol_gram (xi : Fin 3 → ℝ) :
    symbolMatrix xi * (symbolMatrix xi).transpose =
      (∑ j : Fin 3, (xi j)^2) • (1 : KerRealE1Clifford922.Mat) := by
  have h := gram_of_table (fun j => (KerRealE1Clifford922.A j).transpose)
    (by simpa only [Matrix.transpose_transpose] using KerRealE1Clifford922.clifford_right) xi
  simpa only [symbolMatrix, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.transpose_transpose] using h

private theorem norm_sq_dot (v : E) :
    ‖v‖^2 = dotProduct (fun i => v i) (fun i => v i) := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) v]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [dotProduct, pow_two]

private theorem norm_sq_of_gram (M : KerRealE1Clifford922.Mat) (s : ℝ)
    (h : M.transpose * M = s • (1 : KerRealE1Clifford922.Mat)) (v : E) :
    ‖Matrix.toEuclideanLin M v‖^2 = s * ‖v‖^2 := by
  rw [norm_sq_dot, norm_sq_dot]
  change dotProduct (M *ᵥ (fun i => v i)) (M *ᵥ (fun i => v i)) =
    s * dotProduct (fun i => v i) (fun i => v i)
  calc
    _ = dotProduct (fun i => v i) ((M.transpose * M) *ᵥ (fun i => v i)) := by
      conv_rhs =>
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = _ := by
      rw [h]
      simp [Matrix.smul_mulVec_assoc, dotProduct, Finset.mul_sum, mul_assoc, mul_comm,
        mul_left_comm]

theorem principal_bridge (F : Z → E) (z : Z) :
    principal F z = ∑ j : Fin 3,
      Matrix.toEuclideanLin (KerRealE1Clifford922.A j) (dvec F z j) := by
  ext k
  fin_cases k <;>
    simp [principal, dvec, Matrix.toEuclideanLin_apply, KerRealE1Clifford922.A,
      KerRealE1Clifford922.Ax, KerRealE1Clifford922.Aw, KerRealE1Clifford922.Ay,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem symbol_norm_sq (xi : Fin 3 → ℝ) (v : E) :
    ‖symbol xi v‖ ^ 2 = (∑ j : Fin 3, (xi j) ^ 2) * ‖v‖ ^ 2 :=
  norm_sq_of_gram (symbolMatrix xi) _ (symbol_gram xi) v

theorem transpose_symbol_norm_sq (xi : Fin 3 → ℝ) (v : E) :
    ‖transposeSymbol xi v‖ ^ 2 = (∑ j : Fin 3, (xi j) ^ 2) * ‖v‖ ^ 2 := by
  apply norm_sq_of_gram
  simpa only [Matrix.transpose_transpose] using transpose_symbol_gram xi

/-- No division by the frequency or vector norm; valid on both zero faces. -/
theorem symbol_norm (xi : Fin 3 → ℝ) (v : E) :
    ‖symbol xi v‖ = Real.sqrt (∑ j : Fin 3, (xi j)^2) * ‖v‖ := by
  have hs : 0 ≤ ∑ j : Fin 3, (xi j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := symbol_norm_sq xi v
  have hr := Real.sq_sqrt hs
  have hp : 0 ≤ Real.sqrt (∑ j : Fin 3, (xi j)^2) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (sq_eq_sq₀ (norm_nonneg _) hp).mp
  rw [mul_pow, hr]
  exact h

noncomputable def e0 : E := (WithLp.equiv 2 _).symm ![1,0,0,0]

theorem e0_norm : ‖e0‖ = 1 := by
  have h : ‖e0‖^2 = 1 := by
    simp [e0, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  nlinarith [norm_nonneg e0]

theorem symbolCLM_norm (xi : Fin 3 → ℝ) :
    ‖symbolCLM xi‖ = Real.sqrt (∑ j : Fin 3, (xi j) ^ 2) := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    exact le_of_eq (symbol_norm xi v)
  · have h := (symbolCLM xi).le_opNorm e0
    change ‖symbol xi e0‖ ≤ ‖symbolCLM xi‖ * ‖e0‖ at h
    simpa only [symbol_norm, e0_norm, mul_one] using h

end KerRealE1SymbolBridge924
