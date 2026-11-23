import KWL0RegT1Swap321

set_option autoImplicit false
open MeasureTheory Matrix
namespace KWL0RegT1
open KWL0EstRep (Sp pd Dop)

theorem finite_sum_dot {m n : ℕ} (v : Fin n → Fin m → ℝ) (w : Fin m → ℝ) :
    (∑ i, v i) ⬝ᵥ w = ∑ i, v i ⬝ᵥ w := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem dot_finite_sum {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → Fin m → ℝ) :
    v ⬝ᵥ (∑ i, w i) = ∑ i, v ⬝ᵥ w i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The matrix identity at one summand, without a Clifford premise. -/
theorem mulVec_dot_mulVec {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m → ℝ) :
    A.mulVec u ⬝ᵥ B.mulVec v = u ⬝ᵥ (Aᵀ * B).mulVec v := by
  rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec]

/-- E1: finite-sum bilinearity, valid even for m = 0 and arbitrary fields. -/
theorem dop_sq_expand {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ)
    (φ : Sp → (Fin m → ℝ)) (y : Sp) :
    Dop K φ y ⬝ᵥ Dop K φ y =
      ∑ k, ∑ l, pd φ k y ⬝ᵥ ((K k)ᵀ * K l).mulVec (pd φ l y) := by
  unfold Dop
  calc
    _ = ∑ k, (K k).mulVec (pd φ k y) ⬝ᵥ (∑ l, (K l).mulVec (pd φ l y)) :=
      finite_sum_dot _ _
    _ = ∑ k, ∑ l, (K k).mulVec (pd φ k y) ⬝ᵥ (K l).mulVec (pd φ l y) := by
      exact Finset.sum_congr rfl fun k _ => dot_finite_sum _ _
    _ = _ := Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => mulVec_dot_mulVec (K k) (K l) _ _

end KWL0RegT1
