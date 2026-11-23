import GmAffineMatrix192
open scoped BigOperators
set_option autoImplicit false
namespace GmAffineEntrySumNorm1301
abbrev Mat := Matrix (Fin 24) (Fin 24) ℂ
noncomputable def N (X : Mat) : ℝ := ∑ p, ∑ q, ‖X p q‖
noncomputable def J (m : ℕ) (K : ℝ → Mat) : Mat :=
  fun p q => iteratedDeriv m (fun t : ℝ => K t p q) 0
theorem N_nonneg (X : Mat) : 0 ≤ N X :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
theorem N_add (X Y : Mat) : N (X + Y) ≤ N X + N Y := by
  unfold N
  simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => norm_add_le _ _))
theorem N_smul (c : ℂ) (X : Mat) : N (c • X) = ‖c‖ * N X := by
  simp only [N, Matrix.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]
theorem row_le (Y : Mat) (h : Fin 24) : (∑ q, ‖Y h q‖) ≤ N Y := by
  exact Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg (fun q _ => norm_nonneg (Y i q))) (Finset.mem_univ h)
theorem N_mul (X Y : Mat) : N (X * Y) ≤ N X * N Y := by
  unfold N at ⊢
  calc
    (∑ p, ∑ q, ‖(X * Y) p q‖) ≤
        ∑ p, ∑ q, ∑ h, ‖X p h‖ * ‖Y h q‖ := by
      apply Finset.sum_le_sum; intro p _
      apply Finset.sum_le_sum; intro q _
      simpa only [Matrix.mul_apply, norm_mul] using
        (norm_sum_le (s := Finset.univ) (f := fun h => X p h * Y h q))
    _ = ∑ p, ∑ h, ‖X p h‖ * (∑ q, ‖Y h q‖) := by
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ p, ∑ h, ‖X p h‖ * N Y := by
      exact Finset.sum_le_sum (fun p _ => Finset.sum_le_sum
        (fun h _ => mul_le_mul_of_nonneg_left (row_le Y h) (norm_nonneg _)))
    _ = (∑ p, ∑ q, ‖X p q‖) * (∑ p, ∑ q, ‖Y p q‖) := by
      simp only [N, Finset.sum_mul]
theorem jet_identity (A B : Mat) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (m : ℕ) (hm : 1 ≤ m) (hm6 : m ≤ 6) :
    J m (fun t => (A + (t : ℂ) • B) * K t) =
      A * J m K + (m : ℂ) • (B * J (m - 1) K) := by
  ext p q
  exact GmAffineMatrix192.ordered_affine_sixjet A B K hK m hm hm6 p q
theorem ordered_affine_norm (A B : Mat) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (m : ℕ) (hm : 1 ≤ m) (hm6 : m ≤ 6) :
    N (J m (fun t => (A + (t : ℂ) • B) * K t)) ≤
      N A * N (J m K) + (m : ℝ) * N B * N (J (m - 1) K) := by
  rw [jet_identity A B K hK m hm hm6]
  calc
    _ ≤ N (A * J m K) + N ((m : ℂ) • (B * J (m - 1) K)) := N_add _ _
    _ = N (A * J m K) + (m : ℝ) * N (B * J (m - 1) K) := by
      rw [N_smul]; simp
    _ ≤ N A * N (J m K) + (m : ℝ) * (N B * N (J (m - 1) K)) :=
      add_le_add (N_mul _ _) (mul_le_mul_of_nonneg_left (N_mul _ _) (Nat.cast_nonneg m))
    _ = _ := by ring
theorem order_zero (A : Mat) (K : ℝ → Mat) : N (A * K 0) ≤ N A * N (K 0) :=
  N_mul A (K 0)
end GmAffineEntrySumNorm1301
