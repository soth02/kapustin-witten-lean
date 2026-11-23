import KWL0RegT1Scalar321

set_option autoImplicit false

open MeasureTheory Matrix

namespace KWL0RegT1

open KWL0EstRep (Sp pd)

/-- A matrix entry times a derivative product is genuinely integrable. -/
theorem matrix_term_integrable {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (k l : Fin 3) (c d : Fin m) :
    Integrable (fun y => M c d * (pd φ k y c * pd φ l y d)) := by
  have hcc : HasCompactSupport (fun y => φ y c) :=
    hc.comp_left (g := fun v : Fin m → ℝ => v c) rfl
  exact (first_product_integrable (fun y => φ y c) (fun y => φ y d)
    (contDiff_pi.mp hφ c) (contDiff_pi.mp hφ d) hcc k l).const_mul (M c d)

/-- Literal finite matrix pairing expansion, with integrability before each interchange. -/
theorem pairing_integral_expand {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (k l : Fin 3) :
    (∫ y, pd φ k y ⬝ᵥ M.mulVec (pd φ l y)) =
      ∑ c, ∑ d, M c d * (∫ y, pd φ k y c * pd φ l y d) := by
  have ht := matrix_term_integrable M φ hφ hc k l
  calc
    (∫ y, pd φ k y ⬝ᵥ M.mulVec (pd φ l y)) =
        ∫ y, ∑ c, ∑ d, M c d * (pd φ k y c * pd φ l y d) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      simp only [dotProduct, mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ c, ∫ y, ∑ d, M c d * (pd φ k y c * pd φ l y d) :=
      integral_finset_sum _ (fun c _ => integrable_finset_sum _ (fun d _ => ht c d))
    _ = ∑ c, ∑ d, ∫ y, M c d * (pd φ k y c * pd φ l y d) := by
      apply Finset.sum_congr rfl
      intro c _
      exact integral_finset_sum _ (fun d _ => ht c d)
    _ = ∑ c, ∑ d, M c d * (∫ y, pd φ k y c * pd φ l y d) := by
      simp only [integral_mul_left]

/-- Exact frozen vector swap. The same arbitrary real matrix appears on both sides. -/
theorem swap_vec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (k l : Fin 3) :
    (∫ y, KWL0EstRep.pd φ k y ⬝ᵥ M.mulVec (KWL0EstRep.pd φ l y)) =
      ∫ y, KWL0EstRep.pd φ l y ⬝ᵥ M.mulVec (KWL0EstRep.pd φ k y) := by
  rw [pairing_integral_expand M φ hφ hc k l, pairing_integral_expand M φ hφ hc l k]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (fun t : ℝ => M c d * t)
  exact swap_scalar (fun y => φ y c) (fun y => φ y d)
    (contDiff_pi.mp hφ c) (contDiff_pi.mp hφ d)
    (hc.comp_left (g := fun v : Fin m → ℝ => v c) rfl) k l

end KWL0RegT1
