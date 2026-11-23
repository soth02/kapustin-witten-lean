import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmConjSymbol266

theorem xi_neg266 (n : Fin 3 → ℤ) (j : Fin 3) : xi (-n) j = -xi n j := by
  simp [xi, Pi.neg_apply]

theorem lam_neg266 (n : Fin 3 → ℤ) : lam (-n) = lam n := by
  simp only [lam, xi_neg266, neg_sq]

theorem conj_Hn266 (n : Fin 3 → ℤ) :
    (Hn (-n)).map (starRingEnd ℂ) = Hn n := by
  ext a b
  simp [Hn, Fin.sum_univ_three, Matrix.map_apply, Matrix.smul_apply,
    Matrix.add_apply, xi_neg266, Jc, cR, map_add, map_mul]
  <;> ring

theorem conj_Tn266 (n : Fin 3 → ℤ) :
    (Tn (-n)).map (starRingEnd ℂ) = Tn n := by
  unfold Tn
  rw [Matrix.map_smul' _ _ _ (map_mul _), conj_Hn266, lam_neg266]
  simp
end GmConjSymbol266
