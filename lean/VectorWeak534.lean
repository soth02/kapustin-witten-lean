import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Support

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2B4Vec534

theorem integrable_test_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} {x : ℝ → F} (hx : LocallyIntegrableOn x (Set.Ioo 0 ρ))
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Set.Ioo 0 ρ) : Integrable (fun b => φ b • x b) := by
  have hi := hx.integrableOn_compact_subset hs hk
  have hiw : Integrable ((tsupport φ).indicator x) :=
    (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2 hi
  have hp := hiw.smul_of_top_right (hc.memLp_top_of_hasCompactSupport hk volume)
  convert hp using 1
  funext b
  by_cases hb : b ∈ tsupport φ
  · simp [Set.indicator_of_mem hb]
  · simp [Set.indicator_of_not_mem hb, image_eq_zero_of_nmem_tsupport hb]

theorem vector_weak_of_scalar {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : ℝ) (x g : ℝ → K)
    (hx : LocallyIntegrableOn x (Set.Ioo 0 ρ))
    (hg : LocallyIntegrableOn g (Set.Ioo 0 ρ))
    (hscal : ∀ (w : K) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 ρ →
      ∫ R in Set.Ioo 0 ρ, ((deriv φ R : ℝ) : ℂ) * ⟪w, x R⟫_ℂ =
        -∫ R in Set.Ioo 0 ρ, (φ R : ℂ) * ⟪w, g R⟫_ℂ) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∫ b, deriv φ b • x b = -∫ b, φ b • g b := by
  intro φ hc hk hs
  have hc1 : ContDiff ℝ 1 φ := hc.of_le (by norm_num)
  have hd := hc1.continuous_deriv le_rfl
  have hds : tsupport (deriv φ) ⊆ Set.Ioo 0 ρ :=
    (closure_minimal (support_deriv_subset (f := φ)) (isClosed_tsupport φ)).trans hs
  have hi := integrable_test_smul hx hd hk.deriv hds
  have hj := integrable_test_smul hg hc.continuous hk hs
  apply ext_inner_left ℂ
  intro w
  rw [inner_neg_right, ← integral_inner hi w, ← integral_inner hj w]
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  have hleft := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume) (s := Set.Ioo 0 ρ) (f := fun b => ((deriv φ b : ℝ) : ℂ) * ⟪w, x b⟫_ℂ)
    (fun b hb => by
      have hz := image_eq_zero_of_nmem_tsupport (fun hm => hb (hds hm))
      simp [hz])
  have hright := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume) (s := Set.Ioo 0 ρ) (f := fun b => (φ b : ℂ) * ⟪w, g b⟫_ℂ)
    (fun b hb => by
      have hz := image_eq_zero_of_nmem_tsupport (fun hm => hb (hs hm))
      simp [hz])
  have hh := hscal w φ hc hk hs
  rwa [hleft, hright] at hh

end Input2B4Vec534
