import RadialDefinitions718
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepAAdAlg066

/-! Algebra of the literal fibre action `diagonalAd`
(KerRealSourceBindCore717 :173-176): commutation with the five signed factor
permutations of RadialFrame718 :24-36, additivity, and Jacobi for
`taubesBracket` (= -2 times the cross product, KerRealSourceBindCore717 :154). -/

/-- Pointwise formula for the literal `diagonalAd` (definitional). -/
theorem diagonalAd_apply (a : Space) (v : V) (r : Fin 8 × Fin 3) :
    diagonalAd a v r =
      taubesBracket a ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => v (r.1, j))) r.2 := rfl

/-- Helper: `diagonalAd a` commutes with every signed factor permutation,
because it acts row by row and `taubesBracket a` is linear. -/
theorem diagonalAd_signedFactors (s : Fin 8 → ℝ) (k : Fin 8 → Fin 8) (a : Space) (v : V) :
    diagonalAd a (signedFactors s k v) = signedFactors s k (diagonalAd a v) := by
  ext ⟨r, j⟩
  fin_cases j <;> simp [diagonalAd_apply, taubesBracket] <;> ring

theorem diagonalAd_gamma1 (a : Space) (v : V) : diagonalAd a (gamma1 v) = gamma1 (diagonalAd a v) :=
  diagonalAd_signedFactors _ _ a v

theorem diagonalAd_gamma2 (a : Space) (v : V) : diagonalAd a (gamma2 v) = gamma2 (diagonalAd a v) :=
  diagonalAd_signedFactors _ _ a v

theorem diagonalAd_rho1 (a : Space) (v : V) : diagonalAd a (rho1 v) = rho1 (diagonalAd a v) :=
  diagonalAd_signedFactors _ _ a v

theorem diagonalAd_rho2 (a : Space) (v : V) : diagonalAd a (rho2 v) = rho2 (diagonalAd a v) :=
  diagonalAd_signedFactors _ _ a v

theorem diagonalAd_rho3 (a : Space) (v : V) : diagonalAd a (rho3 v) = rho3 (diagonalAd a v) :=
  diagonalAd_signedFactors _ _ a v

theorem diagonalAd_add_left (a b : Space) (v : V) :
    diagonalAd (a + b) v = diagonalAd a v + diagonalAd b v := by
  ext ⟨r, j⟩
  fin_cases j <;> simp [diagonalAd_apply, taubesBracket] <;> ring

theorem diagonalAd_add_right (a : Space) (v w : V) :
    diagonalAd a (v + w) = diagonalAd a v + diagonalAd a w := by
  ext ⟨r, j⟩
  fin_cases j <;> simp [diagonalAd_apply, taubesBracket] <;> ring

theorem diagonalAd_sub_left (a b : Space) (v : V) :
    diagonalAd (a - b) v = diagonalAd a v - diagonalAd b v := by
  ext ⟨r, j⟩
  fin_cases j <;> simp [diagonalAd_apply, taubesBracket] <;> ring

theorem diagonalAd_jacobi (a b : Space) (v : V) :
    diagonalAd a (diagonalAd b v) =
      diagonalAd (taubesBracket a b) v + diagonalAd b (diagonalAd a v) := by
  ext ⟨r, j⟩
  fin_cases j <;> simp [diagonalAd_apply, taubesBracket] <;> ring

end Input1StepAAdAlg066
