import KerRealEvenSixNormalForm1177
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! # Sector-2 symbol: left Clifford (Gram) relation and Fin 24 reindex (job kerreal-even6gram-1179-67feb3)

(G1) `symbol2_gram1179`, (G2) `gram_reindex1179`, (R) `reindex24` and `alpha2_gram1179` of TARGET.md.
Only the LEFT relation `α_i† α_j + α_j† α_i = 2 δ_ij Id_{E6}` is stated; no right relation is stated or used.
Route: `symbol2 j = toEuclideanLin (symbolMatrix2 j)`, adjoint = transpose matrix, the 24-slot sum collapses
to the 12 literal rows (`table_dot1179`), then six 6 × 6 row identities. -/
set_option autoImplicit false
noncomputable section

namespace KerRealEvenSixSymbolGram1179
open KerRealEvenSixNormalForm1177 KerRealEvenSixRawRows1174
open scoped Matrix

/-- `(√2)⁻¹ · (√2)⁻¹ = 1/2`. -/
theorem inv_sqrt_two_mul_self1179 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem inv_sqrt_two_sq1179 : (Real.sqrt 2)⁻¹ ^ 2 = 2⁻¹ := by
  rw [sq, inv_sqrt_two_mul_self1179]

/-- The 24-slot placement `outputTableEven6` is an isometric embedding of the 12 rows:
each row lands in exactly one slot and the other 12 slots are zero. -/
theorem table_dot1179 (u v : Fin 12 → ℝ) :
    ∑ p : Fin 8 × Fin 3, outputTableEven6 u p.1 p.2 * outputTableEven6 v p.1 p.2 =
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6 +
        u 7 * v 7 + u 8 * v 8 + u 9 * v 9 + u 10 * v 10 + u 11 * v 11 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_eight, Fin.sum_univ_three, outputTableEven6]
  ring

/-- Entry `(k,l)` of `(symbolMatrix2 i)ᵀ * symbolMatrix2 j` as a 12-term row sum. -/
theorem gram_entry1179 (i j : Fin 3) (k l : Fin 6) :
    ((symbolMatrix2 i)ᵀ * symbolMatrix2 j) k l =
      symbolRows2 i 0 k * symbolRows2 j 0 l + symbolRows2 i 1 k * symbolRows2 j 1 l +
        symbolRows2 i 2 k * symbolRows2 j 2 l + symbolRows2 i 3 k * symbolRows2 j 3 l +
        symbolRows2 i 4 k * symbolRows2 j 4 l + symbolRows2 i 5 k * symbolRows2 j 5 l +
        symbolRows2 i 6 k * symbolRows2 j 6 l + symbolRows2 i 7 k * symbolRows2 j 7 l +
        symbolRows2 i 8 k * symbolRows2 j 8 l + symbolRows2 i 9 k * symbolRows2 j 9 l +
        symbolRows2 i 10 k * symbolRows2 j 10 l + symbolRows2 i 11 k * symbolRows2 j 11 l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, symbolMatrix2, Matrix.of_apply]
  exact table_dot1179 (fun r => symbolRows2 i r k) (fun r => symbolRows2 j r l)

/-- Block (0,0): `A₀ᵀ A₀ = 1` (first discriminator: fixes the matrix route and the √2 normalization). -/
theorem gram_block00_1179 : (symbolMatrix2 0)ᵀ * symbolMatrix2 0 = 1 := by
  ext k l
  rw [gram_entry1179]
  fin_cases k <;> fin_cases l <;>
    simp [symbolRows2, Matrix.one_apply, inv_sqrt_two_mul_self1179] <;> norm_num

theorem gram_block11_1179 : (symbolMatrix2 1)ᵀ * symbolMatrix2 1 = 1 := by
  ext k l
  rw [gram_entry1179]
  fin_cases k <;> fin_cases l <;>
    simp [symbolRows2, Matrix.one_apply, inv_sqrt_two_mul_self1179] <;> norm_num

theorem gram_block22_1179 : (symbolMatrix2 2)ᵀ * symbolMatrix2 2 = 1 := by
  ext k l
  rw [gram_entry1179]
  fin_cases k <;> fin_cases l <;>
    simp [symbolRows2, Matrix.one_apply, inv_sqrt_two_mul_self1179] <;> norm_num

theorem gram_block01_1179 :
    (symbolMatrix2 0)ᵀ * symbolMatrix2 1 + (symbolMatrix2 1)ᵀ * symbolMatrix2 0 = 0 := by
  ext k l
  rw [Matrix.add_apply, gram_entry1179, gram_entry1179]
  fin_cases k <;> fin_cases l <;>
    simp [symbolRows2, inv_sqrt_two_mul_self1179] <;> norm_num

theorem gram_block02_1179 :
    (symbolMatrix2 0)ᵀ * symbolMatrix2 2 + (symbolMatrix2 2)ᵀ * symbolMatrix2 0 = 0 := by
  ext k l
  rw [Matrix.add_apply, gram_entry1179, gram_entry1179]
  fin_cases k <;> fin_cases l <;>
    simp [symbolRows2, inv_sqrt_two_mul_self1179]

theorem gram_block12_1179 :
    (symbolMatrix2 1)ᵀ * symbolMatrix2 2 + (symbolMatrix2 2)ᵀ * symbolMatrix2 1 = 0 := by
  ext k l
  rw [Matrix.add_apply, gram_entry1179, gram_entry1179]
  fin_cases k <;> fin_cases l <;>
    simp [symbolRows2, inv_sqrt_two_mul_self1179]

/-- The matrix form of (G1). -/
theorem gram_matrix1179 (i j : Fin 3) :
    (symbolMatrix2 i)ᵀ * symbolMatrix2 j + (symbolMatrix2 j)ᵀ * symbolMatrix2 i =
      (if i = j then (2 : ℝ) else 0) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  fin_cases i <;> fin_cases j
  · simp [gram_block00_1179, two_smul]
  · simp [gram_block01_1179]
  · simp [gram_block02_1179]
  · rw [add_comm]; simp [gram_block01_1179]
  · simp [gram_block11_1179, two_smul]
  · simp [gram_block12_1179]
  · rw [add_comm]; simp [gram_block02_1179]
  · rw [add_comm]; simp [gram_block12_1179]
  · simp [gram_block22_1179, two_smul]

/-- Adjoint of a matrix map on Euclidean spaces is the transpose map (real scalars). -/
theorem adjoint_toEuclideanLin1179 {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m (Fin 6) ℝ) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanLin A).toContinuousLinearMap =
      (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_toContinuousLinearMap _).symm

/-- Generic bridge: a matrix Gram identity gives the operator Gram identity. -/
theorem gram_bridge1179 {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m (Fin 6) ℝ) (c : ℝ)
    (h : Aᵀ * B + Bᵀ * A = c • (1 : Matrix (Fin 6) (Fin 6) ℝ)) :
    (ContinuousLinearMap.adjoint (Matrix.toEuclideanLin A).toContinuousLinearMap).comp
        (Matrix.toEuclideanLin B).toContinuousLinearMap +
      (ContinuousLinearMap.adjoint (Matrix.toEuclideanLin B).toContinuousLinearMap).comp
        (Matrix.toEuclideanLin A).toContinuousLinearMap
      = c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 6)) := by
  rw [adjoint_toEuclideanLin1179, adjoint_toEuclideanLin1179]
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : Matrix.toEuclideanLin (Aᵀ * B + Bᵀ * A) x = c • x := by
    rw [h, Matrix.toEuclideanLin_apply, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      WithLp.equiv_symm_smul, Equiv.symm_apply_apply]
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, ← hx]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply, Equiv.apply_symm_apply,
    Matrix.mulVec_mulVec, Matrix.add_mulVec, WithLp.equiv_symm_add]

/-- (G1) left Gram relation of the literal sector-2 symbol on `E6`. -/
theorem symbol2_gram1179 : ∀ i j : Fin 3,
    (ContinuousLinearMap.adjoint (KerRealEvenSixNormalForm1177.symbol2 i)).comp
        (KerRealEvenSixNormalForm1177.symbol2 j) +
      (ContinuousLinearMap.adjoint (KerRealEvenSixNormalForm1177.symbol2 j)).comp
        (KerRealEvenSixNormalForm1177.symbol2 i)
      = if i = j then (2 : ℝ) • ContinuousLinearMap.id ℝ KerRealEvenSixNormalForm1177.E6 else 0 := by
  intro i j
  have h := gram_bridge1179 (symbolMatrix2 i) (symbolMatrix2 j) _ (gram_matrix1179 i j)
  simp only [symbol2]
  rw [h]
  split_ifs
  · rfl
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, zero_smul]

/-- (G2) transport to every isometric reindex of the codomain. -/
theorem gram_reindex1179
    (e : KerRealEvenSixNormalForm1177.O24 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24)) : ∀ i j : Fin 3,
    let α : Fin 3 → (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :=
      fun k => (e.toContinuousLinearEquiv :
          KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24)).comp
        (KerRealEvenSixNormalForm1177.symbol2 k)
    (ContinuousLinearMap.adjoint (α i)).comp (α j) + (ContinuousLinearMap.adjoint (α j)).comp (α i)
      = if i = j then (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 6)) else 0 := by
  have hu : (ContinuousLinearMap.adjoint (e.toContinuousLinearEquiv :
        KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24))).comp
      (e.toContinuousLinearEquiv :
        KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24)) = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (fun x => e.norm_map x)
  have key : ∀ S T : EuclideanSpace ℝ (Fin 6) →L[ℝ] KerRealEvenSixNormalForm1177.O24,
      (ContinuousLinearMap.adjoint ((e.toContinuousLinearEquiv :
          KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24)).comp S)).comp
        ((e.toContinuousLinearEquiv :
          KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24)).comp T) =
      (ContinuousLinearMap.adjoint S).comp T := by
    intro S T
    rw [ContinuousLinearMap.adjoint_comp]
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 := DFunLike.congr_fun hu (T x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at h1 ⊢
    rw [h1]
  intro i j
  dsimp only
  rw [key, key]
  exact symbol2_gram1179 i j

/-- (R) the concrete reindex `Fin 8 × Fin 3 ≃ Fin 24` (`finProdFinEquiv`), no choice in its data. -/
noncomputable def reindex24 : KerRealEvenSixNormalForm1177.O24 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 24) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : Fin 8 × Fin 3 ≃ Fin 24)

/-- (R) witness: (G2) at `e := reindex24`. -/
theorem alpha2_gram1179 : ∀ i j : Fin 3,
    let α : Fin 3 → (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :=
      fun k => (reindex24.toContinuousLinearEquiv :
          KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24)).comp
        (KerRealEvenSixNormalForm1177.symbol2 k)
    (ContinuousLinearMap.adjoint (α i)).comp (α j) + (ContinuousLinearMap.adjoint (α j)).comp (α i)
      = if i = j then (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 6)) else 0 :=
  gram_reindex1179 reindex24

end KerRealEvenSixSymbolGram1179
