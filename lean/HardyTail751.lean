import HardyFinite751
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The upper endpoint is removed without assuming the conclusion's
integrability. The positive lower cutoff and scalar continuous-source
restrictions remain explicit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Topology
namespace KerRealStep5HardyPrimitiveFlux751

/-- Uniform finite-interval bounds imply integrability and the bound on a ray.
The finite estimates are used only on bounded intervals, so this is the ordinary
monotone exhaustion argument, not an assumed infinite-interval Hardy estimate. -/
theorem ray_bound_of_finite {c C : ℝ} {f g : ℝ → ℝ}
    (hC : 0 ≤ C) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hlocal : ∀ d, IntegrableOn f (Ioc c d)) (hgi : IntegrableOn g (Ioi c))
    (hfinite : ∀ d, c ≤ d → (∫ x in c..d, f x) ≤ C * ∫ x in c..d, g x) :
    IntegrableOn f (Ioi c) ∧ (∫ x in Ioi c, f x) ≤ C * ∫ x in Ioi c, g x := by
  have hb : ∀ᶠ d : ℝ in atTop, (∫ x in c..d, ‖f x‖) ≤ C * ∫ x in Ioi c, g x := by
    filter_upwards [eventually_ge_atTop c] with d hd
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf _)]
    refine (hfinite d hd).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [intervalIntegral.integral_of_le hd]
    exact setIntegral_mono_set hgi (Eventually.of_forall hg)
      (Eventually.of_forall (fun x hx => hx.1))
  have hfi : IntegrableOn f (Ioi c) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (C * ∫ x in Ioi c, g x) c
      hlocal (tendsto_id : Tendsto (fun d : ℝ => d) atTop atTop) hb
  refine ⟨hfi, ?_⟩
  have hlim := intervalIntegral_tendsto_integral_Ioi c hfi
    (tendsto_id : Tendsto (fun d : ℝ => d) atTop atTop)
  apply le_of_tendsto hlim
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _)] using hb

theorem hardy_tail_one {c : ℝ} {V E : ℝ → ℝ}
    (hc : 0 < c) (hV : Continuous V) (hE : Continuous E)
    (hd : ∀ x, c ≤ x → HasDerivAt V (E x) x) (hVc : V c = 0)
    (hEi : IntegrableOn (fun x => (E x)^2) (Ioi c)) :
    IntegrableOn (fun x => (V x / x)^2) (Ioi c) ∧
      (∫ x in Ioi c, (V x / x)^2) ≤ 4 * ∫ x in Ioi c, (E x)^2 := by
  have hlocal : ∀ d, IntegrableOn (fun x => (V x / x)^2) (Ioc c d) := by
    intro d
    by_cases hcd : c ≤ d
    · have hne : ∀ x ∈ uIcc c d, x ≠ 0 := by
        intro x hx; rw [uIcc_of_le hcd] at hx
        exact ne_of_gt (lt_of_lt_of_le hc hx.1)
      exact (((hV.continuousOn.div continuousOn_id hne).pow 2).intervalIntegrable).1
    · have he : Ioc c d = ∅ := Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hcd))
      simp [he]
  apply ray_bound_of_finite (by norm_num) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    hlocal hEi
  intro d hcd
  exact hardy_finite_one hc hcd hV.continuousOn hE.continuousOn
    (fun x hx => hd x (by rw [uIcc_of_le hcd] at hx; exact hx.1)) hVc

theorem hardy_tail_two {c : ℝ} {V E : ℝ → ℝ}
    (hc : 0 < c) (hV : Continuous V) (hE : Continuous E)
    (hd : ∀ x, c ≤ x → HasDerivAt V (E x) x) (hVc : V c = 0)
    (hEi : IntegrableOn (fun x => (E x / x)^2) (Ioi c)) :
    IntegrableOn (fun x => (V x / x^2)^2) (Ioi c) ∧
      (∫ x in Ioi c, (V x / x^2)^2) ≤ (4/9 : ℝ) * ∫ x in Ioi c, (E x / x)^2 := by
  have hlocal : ∀ d, IntegrableOn (fun x => (V x / x^2)^2) (Ioc c d) := by
    intro d
    by_cases hcd : c ≤ d
    · have hne : ∀ x ∈ uIcc c d, x^2 ≠ 0 := by
        intro x hx; rw [uIcc_of_le hcd] at hx
        exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hc hx.1))
      exact (((hV.continuousOn.div (continuousOn_id.pow 2) hne).pow 2).intervalIntegrable).1
    · have he : Ioc c d = ∅ := Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hcd))
      simp [he]
  apply ray_bound_of_finite (by norm_num) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    hlocal hEi
  intro d hcd
  exact hardy_finite_two hc hcd hV.continuousOn hE.continuousOn
    (fun x hx => hd x (by rw [uIcc_of_le hcd] at hx; exact hx.1)) hVc

end KerRealStep5HardyPrimitiveFlux751
