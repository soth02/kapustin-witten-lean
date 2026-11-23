import Estimate
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false

open Set MeasureTheory

namespace Input2PoleCritical414

/-! Helpers live in the unique sub-namespace `Input2PoleCritical414.CriticalNeg1436`, so that
sibling units sharing `Input2PoleCritical414` cannot collide with them. -/
namespace CriticalNeg1436

/-- The critical weight `s ^ (-(-1/2))` is the square root, for every real `s`. -/
theorem rpow_neg_neg_half (x : ℝ) : x ^ (-(-1 / 2 : ℝ)) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Variation of constants at `lam = -1/2` on `[a, b]`, read in square-root form. -/
theorem variation_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w g : ℝ → E} {d a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbd : b ≤ d)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w (((-1 / 2 : ℝ) / s) • w s + g s) s) :
    Real.sqrt b • w b = Real.sqrt a • w a + ∫ s in a..b, Real.sqrt s • g s := by
  have hgb : ContinuousOn g (Ioc 0 b) :=
    hg.mono (fun s hs => ⟨hs.1, hs.2.trans hbd⟩)
  have hwb : ∀ s ∈ Ioc 0 b, HasDerivAt w (((-1 / 2 : ℝ) / s) • w s + g s) s :=
    fun s hs => hw s ⟨hs.1, hs.2.trans hbd⟩
  have hvar := DecayPos.variation (lam := (-1 / 2 : ℝ)) ha hab hgb hwb
  simp only [rpow_neg_neg_half] at hvar
  rw [hvar]
  abel

/-- The forcing contribution on `[a, b] ⊆ (0, d]` is at most `b G / √2`. -/
theorem forcing_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {d G a b : ℝ} (hG : 0 ≤ G) (ha : 0 < a) (hab : a ≤ b) (hbd : b ≤ d)
    (hg : ContinuousOn g (Ioc 0 d))
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2) :
    (∫ s in a..b, Real.sqrt s * ‖g s‖) ≤ b * G / Real.sqrt 2 := by
  have hi : Icc a b ⊆ Ioc 0 d := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans hbd⟩
  have hi' : Icc b d ⊆ Ioc 0 d :=
    fun s hs => ⟨(ha.trans_le hab).trans_le hs.1, hs.2⟩
  have hf : ContinuousOn (fun s : ℝ => Real.sqrt s) (Icc a b) :=
    Real.continuous_sqrt.continuousOn
  have hgn : ContinuousOn (fun s => ‖g s‖) (Icc a b) := (hg.mono hi).norm
  have hcs := DecayPos.integral_cauchy_sq hab hf hgn
  have hpow : (∫ s in a..b, (Real.sqrt s) ^ 2) = ∫ s in a..b, s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a b := by rwa [uIcc_of_le hab] at hs
    exact Real.sq_sqrt (ha.trans_le hs'.1).le
  rw [hpow, integral_id] at hcs
  have hint1 : IntervalIntegrable (fun s => ‖g s‖ ^ 2) volume a b :=
    (hgn.pow 2).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun s => ‖g s‖ ^ 2) volume b d :=
    (((hg.mono hi').norm).pow 2).intervalIntegrable_of_Icc hbd
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have htail : 0 ≤ ∫ s in b..d, ‖g s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hbd (fun s _ => sq_nonneg _)
  have hH : (∫ s in a..b, ‖g s‖ ^ 2) ≤ G ^ 2 := by
    have := he a ⟨ha, hab.trans hbd⟩
    linarith
  have hH0 : 0 ≤ ∫ s in a..b, ‖g s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg _)
  have hJ0 : 0 ≤ ∫ s in a..b, Real.sqrt s * ‖g s‖ :=
    intervalIntegral.integral_nonneg hab
      (fun s _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hK0 : 0 ≤ (b ^ 2 - a ^ 2) / 2 := by nlinarith
  have hJsq : (∫ s in a..b, Real.sqrt s * ‖g s‖) ^ 2 ≤ b ^ 2 / 2 * G ^ 2 := by
    calc (∫ s in a..b, Real.sqrt s * ‖g s‖) ^ 2
        ≤ (b ^ 2 - a ^ 2) / 2 * ∫ s in a..b, ‖g s‖ ^ 2 := hcs
      _ ≤ (b ^ 2 - a ^ 2) / 2 * G ^ 2 := mul_le_mul_of_nonneg_left hH hK0
      _ ≤ b ^ 2 / 2 * G ^ 2 := by nlinarith [sq_nonneg G, sq_nonneg a]
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hR0 : 0 ≤ b * G / Real.sqrt 2 :=
    div_nonneg (mul_nonneg (ha.le.trans hab) hG) h2.le
  have hR : (b * G / Real.sqrt 2) ^ 2 = b ^ 2 / 2 * G ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  nlinarith

/-- Key one-sided estimate: `√b ‖w b‖ ≤ √a ‖w a‖ + b G / √2` for `0 < a ≤ b ≤ d`. -/
theorem key_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w g : ℝ → E} {d G a b : ℝ} (hG : 0 ≤ G) (ha : 0 < a) (hab : a ≤ b) (hbd : b ≤ d)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w (((-1 / 2 : ℝ) / s) • w s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2) :
    Real.sqrt b * ‖w b‖ ≤ Real.sqrt a * ‖w a‖ + b * G / Real.sqrt 2 := by
  have hvar := variation_half ha hab hbd hg hw
  have hn := norm_add_le (Real.sqrt a • w a) (∫ s in a..b, Real.sqrt s • g s)
  rw [← hvar, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hnorm : ‖∫ s in a..b, Real.sqrt s • g s‖ ≤ ∫ s in a..b, Real.sqrt s * ‖g s‖ := by
    have ht := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s => Real.sqrt s • g s) hab
    refine ht.trans_eq ?_
    apply intervalIntegral.integral_congr
    intro s _
    simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s)]
  have hf := forcing_bound hG ha hab hbd hg he
  linarith

end CriticalNeg1436

theorem critical_neg_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w g : ℝ → E} {d G : ℝ} (hd : 0 < d) (hG : 0 ≤ G)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w (((-1 / 2 : ℝ) / s) • w s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2)
    (hsmall : ∀ η : ℝ, 0 < η → ∀ a₁ ∈ Ioc 0 d, ∃ a ∈ Ioc 0 a₁, a * ‖w a‖ ^ 2 < η) :
    ∀ b ∈ Ioc 0 d, ‖w b‖ ≤ G / Real.sqrt 2 * Real.sqrt b := by
  intro b hb
  have hmain : Real.sqrt b * ‖w b‖ ≤ b * G / Real.sqrt 2 := by
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    obtain ⟨a, ha, hsm⟩ := hsmall (ε ^ 2) (by positivity) b hb
    have hk := CriticalNeg1436.key_estimate hG ha.1 ha.2 hb.2 hg hw he
    have hsq : (Real.sqrt a * ‖w a‖) ^ 2 = a * ‖w a‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.1.le]
    have hx0 : 0 ≤ Real.sqrt a * ‖w a‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hlt : Real.sqrt a * ‖w a‖ < ε := by nlinarith
    linarith
  have hb0 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb.1
  have hbb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.1.le
  refine le_of_mul_le_mul_left ?_ hb0
  calc Real.sqrt b * ‖w b‖ ≤ b * G / Real.sqrt 2 := hmain
    _ = (Real.sqrt b * Real.sqrt b) * G / Real.sqrt 2 := by rw [hbb]
    _ = Real.sqrt b * (G / Real.sqrt 2 * Real.sqrt b) := by ring

end Input2PoleCritical414
