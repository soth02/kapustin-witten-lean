import Mathlib.MeasureTheory.Integral.MeanInequalities

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntWeightedCS223
open MeasureTheory
open scoped ENNReal

/-! Weighted Cauchy–Schwarz for lower Lebesgue integrals (planner unit kernel/224/KCI-cs).

Proof: Hölder `ENNReal.lintegral_mul_le_Lp_mul_Lq` with `p = q = 2`
(`Real.HolderConjugate.two_two`) applied to `f = F * k ^ (1/2)` and `g = k ^ (1/2)`,
then squaring.  All values in `ℝ≥0∞`, `⊤` allowed; only a.e.-measurability is used. -/

/-- `(k ^ (1/2)) * (k ^ (1/2)) = k` in `ℝ≥0∞` (including `k = ⊤` and `k = 0`). -/
theorem sqrt_mul_sqrt_ennreal (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_add_of_nonneg (x := a) (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
  norm_num

/-- `(a ^ (1/2)) ^ 2 = a` in `ℝ≥0∞`. -/
theorem sqrt_sq_ennreal (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [sq, sqrt_mul_sqrt_ennreal]

theorem lintegral_weighted_cs223 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F k : α → ℝ≥0∞) (hF : AEMeasurable F μ) (hk : AEMeasurable k μ) :
    (∫⁻ x, F x * k x ∂μ) ^ 2 ≤ (∫⁻ x, k x ∂μ) * ∫⁻ x, F x ^ 2 * k x ∂μ := by
  -- Hölder with p = q = 2 for f = F * k^(1/2), g = k^(1/2)
  have hs : AEMeasurable (fun x => k x ^ (1 / 2 : ℝ)) μ := hk.pow_const _
  have hf : AEMeasurable (fun x => F x * k x ^ (1 / 2 : ℝ)) μ := hF.mul hs
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hs
  have hfg : ∀ x, ((fun x => F x * k x ^ (1 / 2 : ℝ)) * fun x => k x ^ (1 / 2 : ℝ)) x
      = F x * k x := by
    intro x
    simp only [Pi.mul_apply]
    rw [mul_assoc, sqrt_mul_sqrt_ennreal]
  have hf2 : ∀ x, (F x * k x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = F x ^ 2 * k x := by
    intro x
    rw [ENNReal.rpow_two, mul_pow, sqrt_sq_ennreal]
  have hg2 : ∀ x, (k x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = k x := by
    intro x
    rw [ENNReal.rpow_two, sqrt_sq_ennreal]
  have e1 : ∫⁻ a, ((fun x => F x * k x ^ (1 / 2 : ℝ)) * fun x => k x ^ (1 / 2 : ℝ)) a ∂μ
      = ∫⁻ x, F x * k x ∂μ := lintegral_congr hfg
  have e2 : ∫⁻ a, (F a * k a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ = ∫⁻ x, F x ^ 2 * k x ∂μ :=
    lintegral_congr hf2
  have e3 : ∫⁻ a, (k a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ = ∫⁻ x, k x ∂μ := lintegral_congr hg2
  rw [e1, e2, e3] at hH
  -- hH : ∫ F k ≤ (∫ F² k) ^ (1/2) * (∫ k) ^ (1/2)
  calc (∫⁻ x, F x * k x ∂μ) ^ 2
      ≤ ((∫⁻ x, F x ^ 2 * k x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, k x ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ x, F x ^ 2 * k x ∂μ) * (∫⁻ x, k x ∂μ) := by
        rw [mul_pow, sqrt_sq_ennreal, sqrt_sq_ennreal]
    _ = (∫⁻ x, k x ∂μ) * ∫⁻ x, F x ^ 2 * k x ∂μ := mul_comm _ _

/-- Arbitrary-argument consumer: the export applied to fully general bound arguments,
in the shape a Schur-test caller (KCI-schur) uses it, with the factors kept as stated. -/
theorem lintegral_weighted_cs223_consumer {β : Type*} [MeasurableSpace β] (ν : Measure β)
    (G w : β → ℝ≥0∞) (hG : AEMeasurable G ν) (hw : AEMeasurable w ν) :
    (∫⁻ y, G y * w y ∂ν) ^ 2 ≤ (∫⁻ y, w y ∂ν) * ∫⁻ y, G y ^ 2 * w y ∂ν :=
  lintegral_weighted_cs223 ν G w hG hw

end KerRealKCIntWeightedCS223
