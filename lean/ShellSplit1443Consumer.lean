import DefectVanishing1440
import ShellSplit1443

/-! Literal importing consumer: the conclusion of `Input2ShellSplit430.shell_split_tendsto`
is passed as the `hshell` argument of the accepted `Input2DefectVanish422.defect_lintegral_zero`
on `Ioo 0 1`, with no extra integrability binder; `hAc`, `hv` are derived from `hAd`, `hvd`. -/

set_option autoImplicit false

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace ShellSplit1443Consumer

theorem defect_lintegral_zero_of_split {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B A' : ℝ → F →L[ℝ] F) (v v' : ℝ → F) (μ : ℂ)
    (hAd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' b) b)
    (hvd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' b) b)
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : F, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ)
    (hB : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x : F, ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (v' b) + B b (v b) = μ • v b)
    (hμ : μ.im ≠ 0)
    (χ e q : ℕ → ℝ → ℝ) (hχ : ∀ n, ContDiff ℝ 1 (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχs : ∀ n, tsupport (χ n) ⊆ Set.Ioo 0 1) (hχ0 : ∀ n t, 0 ≤ χ n t)
    (hχ1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n => χ n t) atTop (nhds 1))
    (hec : ∀ n, Continuous (e n)) (hqc : ∀ n, Continuous (q n))
    (he0 : ∀ᶠ n in atTop, ∃ a' c' : ℝ, 0 < a' ∧ c' < 1 ∧
      ∀ b, b ∉ Set.Ioo a' c' → e n b = 0)
    (hq0 : ∀ᶠ n in atTop, ∃ a' c' : ℝ, 0 < a' ∧ c' < 1 ∧
      ∀ b, b ∉ Set.Ioo a' c' → q n b = 0)
    (hsplit : ∀ᶠ n in atTop, ∀ b, deriv (χ n) b = e n b + q n b)
    (hel : Tendsto (fun n => ∫ t, ((e n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0))
    (hql : Tendsto (fun n => ∫ t, ((q n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0)) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖v t‖ ^ 2) = 0 :=
  Input2DefectVanish422.defect_lintegral_zero A B A' v v' μ hAd hvd hA hB heq hμ
    χ hχ hχc hχs hχ0 hχ1
    (Input2ShellSplit430.shell_split_tendsto A v χ e q
      (fun b hb => (hAd b hb).continuousAt.continuousWithinAt)
      (fun b hb => (hvd b hb).continuousAt.continuousWithinAt)
      hec hqc he0 hq0 hsplit hel hql)

end ShellSplit1443Consumer
