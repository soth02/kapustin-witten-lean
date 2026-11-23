import Input1NorthCapArea
import Input1NorthCutoff
set_option autoImplicit false
noncomputable section
open Finset Set MeasureTheory KWKerRealSourceBindCore717 Input1StepACutoff Input1NorthCutoff
open Input1NorthCapArea
open scoped ContDiff
namespace Input1NorthCapacity

theorem error_nonneg (θ : ℝ → ℝ) (g : Sphere → V) (p : Sphere) : 0 ≤ error θ g p :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem error_measurable (θ : ℝ → ℝ) (hs : ContDiff ℝ ∞ θ) (g : Sphere → V)
    (hm : AEStronglyMeasurable (fun p => ‖g p‖^2) area) : AEStronglyMeasurable (error θ g) area := by
  have hc : Continuous (fun p : Sphere => deriv θ (tau p)^2 * (1 - tau p^2)) :=
    (((hs.continuous_deriv (by simp)).comp continuous_tau).pow 2).mul
      (continuous_const.sub (continuous_tau.pow 2))
  exact (hc.aestronglyMeasurable.mul hm).congr (ae_of_all _ (fun p => (error_eq θ g p).symm))

/-- Each derivative annulus has uniformly bounded surface energy. -/
theorem layer_energy {e C M : ℝ} (he : 0 < e) (he' : e ≤ 1/8)
    (hb : ∀ s : ℝ, 0 < s → ∀ t : ℝ, |deriv (chi s) t| ≤ C/s)
    (g : Sphere → V) (hm : AEStronglyMeasurable (fun p => ‖g p‖^2) area)
    (hM : ∀ p ∈ cap (2*e), tau p < 1 → ‖g p‖ ≤ M) (k : ℕ) :
    Integrable (error (layer e k) g) area ∧
      (∫ p, error (layer e k) g p ∂area) ≤ 48*Real.pi*C^2*M^2 := by
  let s := scale e k
  have hs : 0 < s := scale_pos he k
  have hs' : s ≤ e := by simpa [s,scale] using scale_anti he.le (Nat.zero_le k)
  let A := 4*C^2*M^2/s
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hbound (p : Sphere) : error (layer e k) g p ≤ (cap (2*s)).indicator (fun _ => A) p := by
    rw [error_eq, layer_deriv, neg_sq]
    by_cases ht : 1-tau p ∈ Icc s (2*s)
    · have hp : p ∈ cap (2*s) := by change 1-2*s ≤ tau p; linarith [ht.2]
      rw [indicator_of_mem hp]
      have hp' : p ∈ cap (2*e) := by change 1-2*e ≤ tau p; linarith [ht.2]
      have hsq := mul_self_le_mul_self (abs_nonneg _) (hb s hs (1-tau p))
      rw [← sq, sq_abs, ← sq] at hsq
      have ht1 : 1 - tau p^2 ≤ 4*s := by nlinarith [sq_nonneg (1 - tau p), ht.2]
      have h1 := mul_le_mul_of_nonneg_left ht1 (sq_nonneg (deriv (chi s) (1-tau p)))
      have h2 := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 4*s)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg ‖g p‖)
      have hnorm := hM p hp' (by linarith [ht.1])
      have h4 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (g p)]) hnorm)
        (by positivity : 0 ≤ (C/s)^2 * (4*s))
      exact h3.trans (h4.trans_eq (by dsimp [A]; field_simp; ring))
    · rw [chi_deriv_off hs ht, zero_pow (by decide), zero_mul, zero_mul]
      exact indicator_nonneg (fun _ _ => ha) _
  have hi : Integrable ((cap (2*s)).indicator (fun _ : Sphere => A)) area :=
    (integrable_const A).indicator (measurable_cap _)
  have hge := hi.mono' (error_measurable _ (layer_smooth e k) g hm) (ae_of_all _ (fun p => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (error_nonneg _ _ _)] using hbound p))
  refine ⟨hge, (integral_mono hge hi hbound).trans ?_⟩
  rw [integral_indicator (measurable_cap _), setIntegral_const, smul_eq_mul]
  have hl := mul_le_mul_of_nonneg_right (cap_area (d := 2*s) (by positivity) (by linarith)) ha
  apply hl.trans_eq
  dsimp [A]
  field_simp
  ring

/-- On the original upper-sphere area, the averaged cutoff has energy O(1/(N+1)) for a
trace bounded in the cap. The constant is independent of its radius and the number of layers. -/
theorem north_capacity : ∃ K : ℝ, 0 ≤ K ∧ ∀ {e M : ℝ}, 0 < e → e ≤ 1/8 →
    ∀ (g : Sphere → V), AEStronglyMeasurable (fun p => ‖g p‖^2) area →
    (∀ p ∈ cap (2*e), tau p < 1 → ‖g p‖ ≤ M) → ∀ (N : ℕ),
    (∫ p, error (northCut e N) g p ∂area) ≤ K * M^2 / (N+1) := by
  obtain ⟨C,_,hb⟩ := exists_chi_deriv_bound
  refine ⟨48*Real.pi*C^2, by positivity, ?_⟩
  intro e M he he' g hm hM N
  have hi := layer_energy he he' hb g hm hM
  have hEq (p : Sphere) : error (northCut e N) g p =
      (∑ k ∈ range (N+1), error (layer e k) g p) / ((N:ℝ)+1)^2 := by
    simp only [error_eq, northCut_deriv, div_pow, layer_deriv_sq_sum he, ← sum_mul]
    ring
  simp_rw [hEq]
  rw [integral_div, integral_finset_sum _ (fun k _ => (hi k).1)]
  have hb' := sum_le_sum (s := range (N+1)) (fun k _ => (hi k).2)
  have hn : (0:ℝ) < N+1 := by positivity
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hb'
  apply (div_le_div_of_nonneg_right hb' (sq_nonneg _)).trans_eq
  field_simp
  ring

end Input1NorthCapacity
