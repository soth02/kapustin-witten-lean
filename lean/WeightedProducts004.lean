/-
Branch `actual-integrability-004`, module 2 of 3.

The generic weighted-product theorem over the EXPOSED clauses of `ClassT093`,
and the actual original-domain primary target `P004`, whose only hypotheses are
the original core, radius and integer-mode conditions.  No `ClassT093`,
integrability, boundedness, endpoint-zero or coefficient-sign supplier survives.
-/
import ActualData004

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWIntegrability004

open KWInteger084
open KWData086
open KWHigh093

theorem profile004_false (p : Pair084) (r h : ℝ) (i : Fin 24) :
    profile004 false p r h i = uMer086 p r h i := by simp [profile004]

theorem profile004_true (p : Pair084) (r h : ℝ) (i : Fin 24) :
    profile004 true p r h i = vMer086 p r h i := by simp [profile004]

theorem profileDeriv004_false (p : Pair084) (r h : ℝ) (i : Fin 24) :
    profileDeriv004 false p r h i = du086 p r h i := by simp [profileDeriv004]

theorem profileDeriv004_true (p : Pair084) (r h : ℝ) (i : Fin 24) :
    profileDeriv004 true p r h i = dv086 p r h i := by simp [profileDeriv004]

/-! ### Generic weighted products from the exposed class clauses -/

/-- **Generic weighted-product integrability.**  Two scalar profiles that are
smooth on `Ioo 0 1`, vanish on a common equatorial collar `Ioo 0 δ`, obey the
`O(s)` value bound and the `s`-weighted derivative bound near the pole give three
SEPARATELY absolutely integrable weighted products, for every finite power `a`
of `1/h`.  No sign, cancellation or positivity is used. -/
theorem weighted_products_generic004
    (F G : ℝ → ℝ) (δ C ρ : ℝ)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (0:ℝ) 1))
    (hGc : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (0:ℝ) 1))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hFz : ∀ h ∈ Set.Ioo (0:ℝ) δ, F h = 0)
    (hGz : ∀ h ∈ Set.Ioo (0:ℝ) δ, G h = 0)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hFb : ∀ h ∈ Set.Ioo ρ 1, |F h| ≤ C * s093 h)
    (hGb : ∀ h ∈ Set.Ioo ρ 1, |G h| ≤ C * s093 h)
    (hdFb : ∀ h ∈ Set.Ioo ρ 1, s093 h * |deriv F h| ≤ C)
    (hdGb : ∀ h ∈ Set.Ioo ρ 1, s093 h * |deriv G h| ≤ C)
    (a : ℕ) :
    MeasureTheory.IntegrableOn
      (fun h : ℝ => (1 - h^2) * deriv F h * deriv G h / h^a) (Set.Ioo (0:ℝ) 1) ∧
    MeasureTheory.IntegrableOn
      (fun h : ℝ => F h * G h / ((1 - h^2) * h^a)) (Set.Ioo (0:ℝ) 1) ∧
    MeasureTheory.IntegrableOn
      (fun h : ℝ => F h * deriv G h / h^a) (Set.Ioo (0:ℝ) 1) := by
  classical
  -- continuity of the four constituents on the open height interval
  have hcF : ContinuousOn F (Set.Ioo (0:ℝ) 1) := hFc.continuousOn
  have hcG : ContinuousOn G (Set.Ioo (0:ℝ) 1) := hGc.continuousOn
  have hcdF : ContinuousOn (deriv F) (Set.Ioo (0:ℝ) 1) :=
    (((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hFc).2).continuousOn
  have hcdG : ContinuousOn (deriv G) (Set.Ioo (0:ℝ) 1) :=
    (((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hGc).2).continuousOn
  have hpow : ContinuousOn (fun h : ℝ => h^a) (Set.Ioo (0:ℝ) 1) :=
    (continuous_pow a).continuousOn
  have hone : ContinuousOn (fun h : ℝ => 1 - h^2) (Set.Ioo (0:ℝ) 1) :=
    continuousOn_const.sub ((continuous_pow 2).continuousOn)
  -- elementary facts on the pole interval
  have hsq : ∀ h : ℝ, h ∈ Set.Ioo ρ 1 → s093 h * s093 h = 1 - h^2 := by
    intro h hx
    have hh0 : 0 < h := lt_trans hρ0 hx.1
    show Real.sqrt (1 - h^2) * Real.sqrt (1 - h^2) = 1 - h^2
    exact Real.mul_self_sqrt (by nlinarith [hx.2])
  have hsnn : ∀ h : ℝ, (0:ℝ) ≤ s093 h := by
    intro h; show (0:ℝ) ≤ Real.sqrt (1 - h^2); exact Real.sqrt_nonneg _
  have hdelz : ∀ h ∈ Set.Ioo (0:ℝ) δ, deriv F h = 0 ∧ deriv G h = 0 := by
    intro h hh
    exact ⟨deriv_eq_zero_of_collar004 F δ hFz hh, deriv_eq_zero_of_collar004 G δ hGz hh⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) weighted derivative product
    refine integrableOn_Ioo01_of_collar_bound004 _ δ ρ (C^2 / ρ^a) hδ0 hδ1 hρ0 hρ1 ?_ ?_ ?_
    · exact ((hone.mul hcdF).mul hcdG).div hpow (fun x hx => pow_ne_zero a (ne_of_gt hx.1))
    · intro h hh; rw [(hdelz h hh).1, (hdelz h hh).2]; ring
    · intro h hx
      have hh0 : 0 < h := lt_trans hρ0 hx.1
      have hnn : (0:ℝ) ≤ 1 - h^2 := by nlinarith [hx.2]
      have hnum : |(1 - h^2) * deriv F h * deriv G h| ≤ C^2 := by
        have e : |(1 - h^2) * deriv F h * deriv G h|
            = (s093 h * |deriv F h|) * (s093 h * |deriv G h|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hnn, ← hsq h hx]; ring
        rw [e]
        calc (s093 h * |deriv F h|) * (s093 h * |deriv G h|) ≤ C * C :=
              mul_le_mul (hdFb h hx) (hdGb h hx)
                (mul_nonneg (hsnn h) (abs_nonneg _)) hC
          _ = C^2 := by ring
      rw [abs_div, abs_of_pos (pow_pos hh0 a), div_le_div_iff (pow_pos hh0 a) (pow_pos hρ0 a)]
      calc |(1 - h^2) * deriv F h * deriv G h| * ρ^a ≤ C^2 * h^a :=
            mul_le_mul hnum (pow_le_pow_left hρ0.le hx.1.le a)
              (pow_pos hρ0 a).le (sq_nonneg C)
        _ = C^2 * h^a := rfl
  · -- (2) weighted value product
    refine integrableOn_Ioo01_of_collar_bound004 _ δ ρ (C^2 / ρ^a) hδ0 hδ1 hρ0 hρ1 ?_ ?_ ?_
    · refine (hcF.mul hcG).div (hone.mul hpow) (fun x hx => ?_)
      exact mul_ne_zero (by nlinarith [hx.1, hx.2]) (pow_ne_zero a (ne_of_gt hx.1))
    · intro h hh; rw [hFz h hh, hGz h hh]; ring
    · intro h hx
      have hh0 : 0 < h := lt_trans hρ0 hx.1
      have hpos : (0:ℝ) < 1 - h^2 := by nlinarith [hx.2]
      have hden : (0:ℝ) < (1 - h^2) * h^a := mul_pos hpos (pow_pos hh0 a)
      have hnum : |F h * G h| ≤ C^2 * (1 - h^2) := by
        rw [abs_mul]
        calc |F h| * |G h| ≤ (C * s093 h) * (C * s093 h) :=
              mul_le_mul (hFb h hx) (hGb h hx) (abs_nonneg _)
                (mul_nonneg hC (hsnn h))
          _ = C^2 * (s093 h * s093 h) := by ring
          _ = C^2 * (1 - h^2) := by rw [hsq h hx]
      rw [abs_div, abs_of_pos hden, div_le_div_iff hden (pow_pos hρ0 a)]
      calc |F h * G h| * ρ^a ≤ (C^2 * (1 - h^2)) * h^a :=
            mul_le_mul hnum (pow_le_pow_left hρ0.le hx.1.le a)
              (pow_pos hρ0 a).le (by nlinarith [sq_nonneg C])
        _ = C^2 * ((1 - h^2) * h^a) := by ring
  · -- (3) mixed value/derivative product
    refine integrableOn_Ioo01_of_collar_bound004 _ δ ρ (C^2 / ρ^a) hδ0 hδ1 hρ0 hρ1 ?_ ?_ ?_
    · exact (hcF.mul hcdG).div hpow (fun x hx => pow_ne_zero a (ne_of_gt hx.1))
    · intro h hh; rw [hFz h hh]; ring
    · intro h hx
      have hh0 : 0 < h := lt_trans hρ0 hx.1
      have hnum : |F h * deriv G h| ≤ C^2 := by
        rw [abs_mul]
        calc |F h| * |deriv G h| ≤ (C * s093 h) * |deriv G h| :=
              mul_le_mul_of_nonneg_right (hFb h hx) (abs_nonneg _)
          _ = C * (s093 h * |deriv G h|) := by ring
          _ ≤ C * C := mul_le_mul_of_nonneg_left (hdGb h hx) hC
          _ = C^2 := by ring
      rw [abs_div, abs_of_pos (pow_pos hh0 a), div_le_div_iff (pow_pos hh0 a) (pow_pos hρ0 a)]
      exact mul_le_mul hnum (pow_le_pow_left hρ0.le hx.1.le a)
        (pow_pos hρ0 a).le (sq_nonneg C)

end KWIntegrability004

#check @KWIntegrability004.weighted_products_generic004
