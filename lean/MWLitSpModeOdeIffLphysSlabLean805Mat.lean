import MWLitSpModeContract784

/-! Job mwlit-m2blean-805-9d9f31, residual (a): the literal matrix fact `(M 3) (M 3)ᵀ = 1`
(kernel decision over ℚ, precedent `KWXprimeU0.Acoord_eq`, XprimeU0:302), its real casts,
and the mulVec consequences used by the residual identity. Only sorry-free 784 defs are used. -/

set_option autoImplicit false
noncomputable section
namespace MWLitSpModeOdeIffLphysSlabLean805
open MWLitSpModeContract784
open scoped Matrix

theorem M3_mul_transpose : KWXprimeU0.M 3 * (KWXprimeU0.M 3).transpose = 1 := by decide +kernel

theorem transpose_mul_M3 : (KWXprimeU0.M 3).transpose * KWXprimeU0.M 3 = 1 :=
  Matrix.mul_eq_one_comm.mp M3_mul_transpose

theorem cast24_eq_mapMatrix (B : Matrix (Fin 24) (Fin 24) ℚ) :
    cast24 B = (Rat.castHom ℝ).mapMatrix B := rfl

theorem cast24_transpose (B : Matrix (Fin 24) (Fin 24) ℚ) :
    cast24 B.transpose = (cast24 B).transpose := Matrix.transpose_map

theorem cast24_mul (B C : Matrix (Fin 24) (Fin 24) ℚ) :
    cast24 (B * C) = cast24 B * cast24 C := by
  simp only [cast24_eq_mapMatrix, map_mul]

theorem cast24_neg (B : Matrix (Fin 24) (Fin 24) ℚ) : cast24 (-B) = -cast24 B := by
  simp only [cast24_eq_mapMatrix, map_neg]

theorem cast24_one : cast24 (1 : Matrix (Fin 24) (Fin 24) ℚ) = 1 := by
  simp only [cast24_eq_mapMatrix, map_one]

theorem castM3_mul_T :
    cast24 (KWXprimeU0.M 3) * (cast24 (KWXprimeU0.M 3)).transpose = 1 := by
  rw [← cast24_transpose, ← cast24_mul, M3_mul_transpose, cast24_one]

theorem castT_mul_M3 :
    (cast24 (KWXprimeU0.M 3)).transpose * cast24 (KWXprimeU0.M 3) = 1 := by
  rw [← cast24_transpose, ← cast24_mul, transpose_mul_M3, cast24_one]

theorem M3_mulVec_M3T (x : Fin 24 → ℝ) :
    cast24 (KWXprimeU0.M 3) *ᵥ (cast24 (KWXprimeU0.M 3).transpose *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, cast24_transpose, castM3_mul_T, Matrix.one_mulVec]

theorem M3_mulVec_Acoord (x : Fin 24 → ℝ) :
    cast24 (KWXprimeU0.M 3) *ᵥ (cast24 KWXprimeU0.Acoord *ᵥ x) = -(cast24 KWXprimeU0.B1 *ᵥ x) := by
  rw [show KWXprimeU0.Acoord = -(KWXprimeU0.M 3).transpose * KWXprimeU0.B1 from rfl,
    cast24_mul, cast24_neg, cast24_transpose, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, castM3_mul_T, Matrix.one_mul, Matrix.neg_mulVec]

theorem M3_mulVec_Jcoord (j : Fin 3) (x : Fin 24 → ℝ) :
    cast24 (KWXprimeU0.M 3) *ᵥ (cast24 (Jcoord j) *ᵥ x) = cast24 (KWXprimeU0.M j.castSucc) *ᵥ x := by
  rw [Jcoord, cast24_mul, cast24_transpose, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, castM3_mul_T,
    Matrix.one_mul]

theorem M3_mulVec_Kmat (n : Fin 3 → ℤ) (x : Fin 24 → ℝ) :
    cast24 (KWXprimeU0.M 3) *ᵥ (Kmat n *ᵥ x) =
      ∑ j : Fin 3, xi n j • (cast24 (KWXprimeU0.M j.castSucc) *ᵥ x) := by
  simp only [Kmat, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.mulVec_add,
    Matrix.mulVec_smul, M3_mulVec_Jcoord]

theorem M3_mulVec_eq_zero {x : Fin 24 → ℝ} (h : cast24 (KWXprimeU0.M 3) *ᵥ x = 0) : x = 0 := by
  have h2 := congrArg (fun v => (cast24 (KWXprimeU0.M 3)).transpose *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, castT_mul_M3, Matrix.one_mulVec, Matrix.mulVec_zero] using h2

end MWLitSpModeOdeIffLphysSlabLean805
