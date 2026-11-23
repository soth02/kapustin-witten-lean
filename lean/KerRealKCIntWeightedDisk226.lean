import KerRealKCIntLocalCauchy225

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntWeightedDisk226
open MeasureTheory
open scoped ENNReal ContDiff

theorem kci_weighted_disk226 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (g : ℂ → ℂ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (w F : ℂ → ℝ)
    (a ρ Γ : ℝ) (hρ : 0 < ρ) (hΓ : 0 ≤ Γ)
    (hw0 : ∀ ζ ∈ Metric.ball (a : ℂ) ρ, 0 ≤ w ζ)
    (hratio : ∀ ζ ∈ Metric.ball (a : ℂ) ρ, ∀ ζ' ∈ Metric.ball (a : ℂ) ρ, w ζ ≤ Γ * w ζ')
    (hdbar : ∀ ζ ∈ Metric.ball (a : ℂ) ρ,
      w ζ * ‖(fderiv ℝ g ζ 1 + Complex.I * fderiv ℝ g ζ Complex.I) / 2‖ ≤ F ζ) :
    (∫⁻ ζ in Metric.ball (a : ℂ) (ρ / 2), ENNReal.ofReal (w ζ ^ 2 * ‖g ζ‖ ^ 2)) ≤
      ENNReal.ofReal (32 * Γ ^ 4 * ρ ^ 2) *
          (∫⁻ ζ in Metric.ball (a : ℂ) ρ, ENNReal.ofReal (F ζ ^ 2)) +
        ENNReal.ofReal (32 * Γ ^ 4 * L ^ 2) *
          (∫⁻ ζ in Metric.ball (a : ℂ) ρ \ Metric.ball (a : ℂ) (ρ / 2),
            ENNReal.ofReal (w ζ ^ 2 * ‖g ζ‖ ^ 2)) := by
  let B := Metric.ball (a : ℂ) ρ
  let D := Metric.ball (a : ℂ) (ρ / 2)
  let A := B \ D
  let d : ℂ → ℂ := fun ζ =>
    (fderiv ℝ g ζ 1 + Complex.I * fderiv ℝ g ζ Complex.I) / 2
  let v := w (a : ℂ)
  have ha : (a : ℂ) ∈ B := Metric.mem_ball_self hρ
  have hv : 0 ≤ v := hw0 _ ha
  have hDB : D ⊆ B := Metric.ball_subset_ball (by linarith)
  have upper (ζ : ℂ) (hζ : ζ ∈ B) : w ζ ^ 2 ≤ Γ ^ 2 * v ^ 2 := by
    have h := mul_self_le_mul_self (hw0 ζ hζ) (hratio ζ hζ _ ha)
    nlinarith
  have lower (ζ : ℂ) (hζ : ζ ∈ B) : v ^ 2 ≤ Γ ^ 2 * w ζ ^ 2 := by
    have h := mul_self_le_mul_self hv (hratio _ ha ζ hζ)
    nlinarith
  have transfer (s : Set ℂ) (hs : MeasurableSet s) (f k : ℂ → ℝ)
      (c : ℝ) (hc : 0 ≤ c) (h : ∀ ζ ∈ s, f ζ ≤ c * k ζ) :
      (∫⁻ ζ in s, ENNReal.ofReal (f ζ)) ≤
        ENNReal.ofReal c * (∫⁻ ζ in s, ENNReal.ofReal (k ζ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hs
    intro ζ hζ
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h ζ hζ)
  have hi := transfer D measurableSet_ball
    (fun ζ => w ζ ^ 2 * ‖g ζ‖ ^ 2) (fun ζ => ‖g ζ‖ ^ 2)
    (Γ ^ 2 * v ^ 2) (by positivity) (by
      intro ζ hζ
      exact mul_le_mul_of_nonneg_right (upper ζ (hDB hζ)) (sq_nonneg _))
  have hf := transfer B measurableSet_ball
    (fun ζ => v ^ 2 * ‖d ζ‖ ^ 2) (fun ζ => F ζ ^ 2) (Γ ^ 2) (sq_nonneg _) (by
      intro ζ hζ
      have hn : 0 ≤ w ζ * ‖d ζ‖ := mul_nonneg (hw0 ζ hζ) (norm_nonneg _)
      have hh := mul_self_le_mul_self hn (hdbar ζ hζ)
      have hl := mul_le_mul_of_nonneg_right (lower ζ hζ) (sq_nonneg ‖d ζ‖)
      have hh' : (w ζ * ‖d ζ‖)^2 ≤ (F ζ)^2 := by nlinarith [hh]
      calc
        v ^ 2 * ‖d ζ‖ ^ 2 ≤ (Γ ^ 2 * w ζ ^ 2) * ‖d ζ‖ ^ 2 := hl
        _ = Γ ^ 2 * (w ζ * ‖d ζ‖)^2 := by ring
        _ ≤ Γ ^ 2 * F ζ ^ 2 := mul_le_mul_of_nonneg_left hh' (sq_nonneg _))
  have hg' := transfer A (measurableSet_ball.diff measurableSet_ball)
    (fun ζ => v ^ 2 * ‖g ζ‖ ^ 2) (fun ζ => w ζ ^ 2 * ‖g ζ‖ ^ 2)
    (Γ ^ 2) (sq_nonneg _) (by
      intro ζ hζ
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right (lower ζ hζ.1) (sq_nonneg ‖g ζ‖))
  simp_rw [ENNReal.ofReal_mul (sq_nonneg v)] at hf hg'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hf hg'
  have he := KerRealKCIntLocalCauchy225.cutoff_local_L2_225
    η L hη h1 h0 hrange hd0 hL g hg a ρ hρ
  have hc (x : ℝ) :
      ENNReal.ofReal (Γ ^ 2 * v ^ 2) * ENNReal.ofReal (32 * x ^ 2) =
      ENNReal.ofReal (32 * Γ ^ 2 * x ^ 2) * ENNReal.ofReal (v ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1 <;> ring
  have hc' (x : ℝ) :
      ENNReal.ofReal (32 * Γ ^ 2 * x ^ 2) * ENNReal.ofReal (Γ ^ 2) =
      ENNReal.ofReal (32 * Γ ^ 4 * x ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1 <;> ring
  calc
    _ ≤ _ := hi
    _ ≤ _ := mul_le_mul_left' he (ENNReal.ofReal (Γ ^ 2 * v ^ 2))
    _ = ENNReal.ofReal (32 * Γ ^ 2 * ρ ^ 2) *
          (ENNReal.ofReal (v ^ 2) * (∫⁻ ζ in B, ENNReal.ofReal (‖d ζ‖ ^ 2))) +
        ENNReal.ofReal (32 * Γ ^ 2 * L ^ 2) *
          (ENNReal.ofReal (v ^ 2) * (∫⁻ ζ in A, ENNReal.ofReal (‖g ζ‖ ^ 2))) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hc, hc]
      simp only [mul_assoc]
      rfl
    _ ≤ _ := add_le_add (mul_le_mul_left' hf _) (mul_le_mul_left' hg' _)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hc', hc']

end KerRealKCIntWeightedDisk226
