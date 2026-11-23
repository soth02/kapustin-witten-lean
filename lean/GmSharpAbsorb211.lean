import GmFiveRowBounds211
open GmAffineEntrySumNorm1301
set_option autoImplicit false
namespace GmActualFiveRows211
theorem absorb_two (r C E L₀ L₁ x A B u v : ℝ)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hE : 0 ≤ E) (hx : 0 ≤ x)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : A ≤ L₀*r) (hB : B ≤ L₁)
    (hu' : u ≤ C*x*E) (hv' : v ≤ C*(r*x)*E)
    (n : ℕ) (hn : n ≤ 6) :
    A*u + (n:ℝ)*B*v ≤ ((L₀+6*L₁)*C)*(r*x)*E := by
  have ha := mul_le_mul hA hu' hu (mul_nonneg hL₀ hr)
  have hb := mul_le_mul hB hv' hv hL₁
  have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hn' : (n:ℝ) ≤ 6 := by exact_mod_cast hn
  have hc := mul_le_mul_of_nonneg_right hn'
    (show 0 ≤ L₁*(C*(r*x)*E) by positivity)
  nlinarith

theorem sharp_matrix_row (r C E L₀ L₁ : ℝ) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (A B : Mat) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (hjets : ∀ m : ℕ, m ≤ 6 → N (J m K) ≤ C*(r⁻¹)^m*E)
    (hA : N A ≤ L₀*r) (hB : N B ≤ L₁) (m : ℕ) (hm : m ≤ 6) :
    N (J m (fun t => (A+(t:ℂ)•B)*K t)) ≤
      ((L₀+6*L₁)*C)*(r*(r⁻¹)^m)*E := by
  have hr0 : 0 < r := by linarith
  by_cases hz : m=0
  · subst m
    rw [jet_zero]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, pow_zero, mul_one]
    have hk := hjets 0 (by omega)
    rw [jet_zero] at hk
    simp only [pow_zero, mul_one] at hk
    have hb := (N_mul A (K 0)).trans
      (mul_le_mul hA hk (N_nonneg _) (mul_nonneg hL₀ hr0.le))
    have hn : 0 ≤ L₁*C*r*E := by positivity
    nlinarith
  · have hp := hjets (m-1) (by omega)
    rw [predecessor_power r hr0 m (by omega)] at hp
    exact (ordered_affine_norm A B K hK m (by omega) hm).trans
      (absorb_two r C E L₀ L₁ ((r⁻¹)^m) _ _ _ _ hr0.le hC hE
        (by positivity) hL₀ hL₁ (N_nonneg _) (N_nonneg _) hA hB
        (hjets m hm) hp m hm)

theorem sharp_scalar_row (r C E : ℝ) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (a b : ℂ) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (hjets : ∀ m : ℕ, m ≤ 6 → N (J m K) ≤ C*(r⁻¹)^m*E)
    (ha : ‖a‖ ≤ 4*r) (hb : ‖b‖ ≤ 4) (m : ℕ) (hm : m ≤ 6) :
    N (J m (fun t => (a+(t:ℂ)*b)•K t)) ≤ (28*C)*(r*(r⁻¹)^m)*E := by
  have hr0 : 0 < r := by linarith
  by_cases hz : m=0
  · subst m
    rw [jet_zero]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, pow_zero, mul_one, N_smul]
    have hk := hjets 0 (by omega)
    rw [jet_zero] at hk
    simp only [pow_zero, mul_one] at hk
    have he := mul_le_mul ha hk (N_nonneg _) (by positivity : (0:ℝ) ≤ 4*r)
    nlinarith [mul_nonneg hr0.le (mul_nonneg hC hE)]
  · have hp := hjets (m-1) (by omega)
    rw [predecessor_power r hr0 m (by omega)] at hp
    have he := absorb_two r C E 4 4 ((r⁻¹)^m) ‖a‖ ‖b‖ _ _ hr0.le hC hE
      (by positivity) (by norm_num) (by norm_num) (N_nonneg _) (N_nonneg _)
      ha hb (hjets m hm) hp m hm
    have he' := (scalar_row_norm a b K hK m (by omega) hm).trans he
    simpa only [show (4+6*4 : ℝ)=28 by norm_num] using he'
end GmActualFiveRows211
