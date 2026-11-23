import PoleLimitSummed1474
import HshellAssembly1448

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace Input2PoleLimitSummed460.HshellConsumer

/-- Actual importing consumer: the accepted `Input2HshellAssembly437.defect_zero_of_product_cutoff`
with its `hql` slot filled by `pole_limit_of_summed_shell` (summed-shell limit `hbsum`, no branch
reconstruction `hsum`/`hbr`).  All other hypotheses of the consumer are retained verbatim. -/
theorem defect_zero_of_summed_shell {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B A' : ℝ → F →L[ℝ] F) (v v' : ℝ → F) (μ : ℂ)
    (hAd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' b) b)
    (hvd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' b) b)
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : F, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ)
    (hB : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x : F, ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (v' b) + B b (v b) = μ • v b)
    (hμ : μ.im ≠ 0)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    (hψnn : ∀ x, 0 ≤ ψ x) (hψle : ∀ x, ψ x ≤ 1)
    {L K : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L) (hK : 0 ≤ K)
    (ε R : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (nhds 0))
    (hR0 : ∀ n, 0 < R n) (hRlim : Tendsto R atTop (nhds 0))
    (hel : Tendsto (fun n => ∫ t, ((((ε n)⁻¹ * deriv ψ (t / ε n)) : ℝ) : ℂ) *
      ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0))
    (hvc : ContinuousOn v (Set.Ioo 0 1))
    (hAK : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ‖A b‖ ≤ K * Real.sqrt (1 - b ^ 2))
    (hbsum : Tendsto (fun η : ℝ =>
      η⁻¹ * (∫ r in (η / 2)..η, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖v t‖ ^ 2) = 0 :=
  Input2HshellAssembly437.defect_zero_of_product_cutoff A B A' v v' μ hAd hvd hA hB heq hμ
    ψ hψ hψ0 hψ1 hψnn hψle hL ε R hε0 hεlim hR0 hRlim hel
    (pole_limit_of_summed_shell ψ hψ hψ0 hψ1 hψnn hψle hL hK ε R hε0 hεlim hR0 hRlim
      A v hvc hAK hbsum)

end Input2PoleLimitSummed460.HshellConsumer
