import Input2GapInverseBeta529
import Input2B4Mass1539

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace Input2B4Header536

/-- Generic radial inverse mass from a self-adjoint beta-gap operator.
Composition of the accepted suppliers 1521 (`scaled_inverse_of_beta_gap`, builds `T`),
1537 (`adjoint_family_l2`, builds `N` and the interior pairing `hN`) and
1539 (`same_function_mass`, the conclusion verbatim). No new analytic mathematics. -/
theorem radial_inverse_mass {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B) (β : ℝ) (hβ : 0 < β)
    (hgap : ∀ v : B.domain, β * ‖(v : K)‖ ≤ ‖B v‖)
    (Γ : K →L[ℂ] K) (hΓiso : ∀ x : K, ‖Γ x‖ = ‖x‖)
    (hΓsq : ∀ x : K, Γ (Γ x) = -x)
    (hΓdom : ∀ v : B.domain, Γ (v : K) ∈ B.domain)
    (hanti : ∀ v : B.domain, B ⟨Γ (v : K), hΓdom v⟩ = -Γ (B v))
    (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hp : 1 ≤ 2 * (β - δ * (β + 1)))
    (M : ℝ → B.domain →ₗ[ℂ] K)
    (hMb : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain, ‖M R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (hMc : ∀ v : B.domain, ContinuousOn (fun R => M R v) (Set.Ioo 0 ρ))
    (u f : ℝ → K)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hW : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∀ v : B.domain,
        IntegrableOn (fun R => ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        IntegrableOn (fun R => ⟪φ R • (v : K), f R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        ∫ R in Set.Ioo 0 ρ, ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ = ∫ R in Set.Ioo 0 ρ, ⟪φ R • (v : K), f R⟫_ℂ) :
    ∫⁻ R in Set.Ioo 0 (ρ / 2), ENNReal.ofReal (‖u R‖ ^ 2 / R) < ⊤ := by
  obtain ⟨T, hT, hTdom, hTB, hTs⟩ :=
    Input2GapInverseBeta529.scaled_inverse_of_beta_gap B hB β hβ hgap
  obtain ⟨N, -, -, hN, -, -⟩ :=
    Input2NFamily1537.adjoint_family_l2 B δ β hδ hβ.le T hT hTdom ρ hρ M hMb hMc
  exact Input2B4Mass1539.same_function_mass B Γ hΓiso hΓsq hΓdom hanti β hβ T hTdom hTB hTs
    ρ hρ M N hN u f hu hf hW δ hδ hT hMb hMc hp

end Input2B4Header536
