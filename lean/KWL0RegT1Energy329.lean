import KWL0RegT1Algebra329

set_option autoImplicit false
open MeasureTheory Matrix
namespace KWL0RegT1
open KWL0EstRep (Sp pd Dop)

/-- Actual integrability of every matrix pairing, before any integral interchange. -/
theorem pairing_integrable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (k l : Fin 3) : Integrable (fun y => pd φ k y ⬝ᵥ M.mulVec (pd φ l y)) := by
  have ht := matrix_term_integrable M φ hφ hc k l
  have hs := integrable_finset_sum Finset.univ (fun c _ =>
    integrable_finset_sum Finset.univ (fun d _ => ht c d))
  convert hs using 1
  funext y
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem dot_transpose {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    u ⬝ᵥ M.mulVec v = v ⬝ᵥ Mᵀ.mulVec u := by
  calc
    _ = M.mulVec v ⬝ᵥ u := dotProduct_comm _ _
    _ = _ := by rw [dotProduct_mulVec, vecMul_transpose]

/-- Integrated swap plus scalar transposition; no symmetry of M is assumed. -/
theorem pairing_transpose_integral {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (k l : Fin 3) :
    (∫ y, pd φ k y ⬝ᵥ M.mulVec (pd φ l y)) =
      ∫ y, pd φ k y ⬝ᵥ Mᵀ.mulVec (pd φ l y) := by
  calc
    _ = ∫ y, pd φ l y ⬝ᵥ M.mulVec (pd φ k y) := swap_vec M φ hφ hc k l
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => dot_transpose M _ _)

/-- Each mixed integral cancels, while a diagonal integral has coefficient one. -/
theorem clifford_pair_integral {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ)
    (hK : ∀ i j, (K i)ᵀ * K j + (K j)ᵀ * K i =
      if i = j then (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) else 0)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (k l : Fin 3) :
    (∫ y, pd φ k y ⬝ᵥ ((K k)ᵀ * K l).mulVec (pd φ l y)) =
      if k = l then (∫ y, pd φ k y ⬝ᵥ pd φ k y) else 0 := by
  have hs : (∫ y, pd φ k y ⬝ᵥ ((K k)ᵀ * K l).mulVec (pd φ l y)) =
      ∫ y, pd φ k y ⬝ᵥ ((K l)ᵀ * K k).mulVec (pd φ l y) := by
    simpa only [transpose_mul, transpose_transpose] using
      pairing_transpose_integral ((K k)ᵀ * K l) φ hφ hc k l
  have hadd := integral_add
    (pairing_integrable ((K k)ᵀ * K l) φ hφ hc k l)
    (pairing_integrable ((K l)ᵀ * K k) φ hφ hc k l)
  have havg :
      (∫ y, pd φ k y ⬝ᵥ ((K k)ᵀ * K l).mulVec (pd φ l y)) +
      (∫ y, pd φ k y ⬝ᵥ ((K l)ᵀ * K k).mulVec (pd φ l y)) =
      ∫ y, pd φ k y ⬝ᵥ (((K k)ᵀ * K l + (K l)ᵀ * K k).mulVec (pd φ l y)) := by
    rw [← hadd]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by simp only [add_mulVec, dotProduct_add]
  rw [hK] at havg
  by_cases hkl : k = l
  · subst l
    simp only [if_pos rfl, ite_true] at havg ⊢
    have hdiag : (∫ y, pd φ k y ⬝ᵥ ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec (pd φ k y)) =
        2 * (∫ y, pd φ k y ⬝ᵥ pd φ k y) := by
      simp only [smul_mulVec_assoc, one_mulVec, dotProduct_smul, smul_eq_mul,
        integral_mul_left]
    rw [hdiag, ← hs] at havg
    linarith
  · simp only [if_neg hkl, zero_mulVec, dotProduct_zero, integral_zero] at havg ⊢
    rw [← hs] at havg
    linarith

/-- E2: the literal constant-one Clifford energy identity. -/
theorem clifford_energy {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ)
    (hK : ∀ i j, (K i)ᵀ * K j + (K j)ᵀ * K i =
      if i = j then (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) else 0)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ y, Dop K φ y ⬝ᵥ Dop K φ y) = ∑ k, ∫ y, pd φ k y ⬝ᵥ pd φ k y := by
  calc
    _ = ∫ y, ∑ k, ∑ l, pd φ k y ⬝ᵥ ((K k)ᵀ * K l).mulVec (pd φ l y) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => dop_sq_expand K φ y)
    _ = ∑ k, ∫ y, ∑ l, pd φ k y ⬝ᵥ ((K k)ᵀ * K l).mulVec (pd φ l y) :=
      integral_finset_sum _ (fun k _ => integrable_finset_sum _
        (fun l _ => pairing_integrable _ φ hφ hc k l))
    _ = ∑ k, ∑ l, ∫ y, pd φ k y ⬝ᵥ ((K k)ᵀ * K l).mulVec (pd φ l y) := by
      exact Finset.sum_congr rfl fun k _ => integral_finset_sum _
        (fun l _ => pairing_integrable _ φ hφ hc k l)
    _ = _ := by simp only [clifford_pair_integral K hK φ hφ hc, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end KWL0RegT1
