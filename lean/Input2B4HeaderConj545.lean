import Input2B4Header536

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace Input2B4HeaderConj545

/-- Pointwise transport of the left integrand through a unitary `Q` commuting with `Γ`:
pairing against `Q.symm z` with remainder `Q.symm m` equals pairing the `Q`-moved vectors
against `z` with remainder `m`. Uses only `inner_map_map`, linearity, `apply_symm_apply`
and `hQΓ`. -/
theorem transport_lhs {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Γ : K →L[ℂ] K) (Q : K ≃ₗᵢ[ℂ] K) (hQΓ : ∀ x : K, Q (Γ x) = Γ (Q x))
    (a b : ℂ) (x y m z : K) :
    ⟪Γ (a • x + b • y) + b • Q.symm m, Q.symm z⟫_ℂ =
      ⟪Γ (a • Q x + b • Q y) + b • m, z⟫_ℂ := by
  rw [← Q.inner_map_map (Γ (a • x + b • y) + b • Q.symm m) (Q.symm z)]
  simp only [map_add, map_smul, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.apply_symm_apply, hQΓ]

/-- Pointwise transport of the right integrand. -/
theorem transport_rhs {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : K ≃ₗᵢ[ℂ] K) (c : ℂ) (x z : K) :
    ⟪c • x, Q.symm z⟫_ℂ = ⟪c • Q x, z⟫_ℂ := by
  rw [← Q.inner_map_map (c • x) (Q.symm z), LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.apply_symm_apply]

/-- Radial inverse mass at knot k: HEADER (`Input2B4Header536.radial_inverse_mass`) applied
at `u' = Q.symm ∘ u`, `f' = Q.symm ∘ f`, `M' R = Q.symm ∘ M R`. No new analytic mathematics. -/
theorem radial_inverse_mass_conj {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B) (β : ℝ) (hβ : 0 < β)
    (hgap : ∀ v : B.domain, β * ‖(v : K)‖ ≤ ‖B v‖)
    (Γ : K →L[ℂ] K) (hΓiso : ∀ x : K, ‖Γ x‖ = ‖x‖)
    (hΓsq : ∀ x : K, Γ (Γ x) = -x)
    (hΓdom : ∀ v : B.domain, Γ (v : K) ∈ B.domain)
    (hanti : ∀ v : B.domain, B ⟨Γ (v : K), hΓdom v⟩ = -Γ (B v))
    (Q : K ≃ₗᵢ[ℂ] K) (hQΓ : ∀ x : K, Q (Γ x) = Γ (Q x))
    (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hp : 1 ≤ 2 * (β - δ * (β + 1)))
    (M : ℝ → B.domain →ₗ[ℂ] K)
    (hMb : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain, ‖M R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (hMc : ∀ v : B.domain, ContinuousOn (fun R => M R v) (Set.Ioo 0 ρ))
    (u f : ℝ → K)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hW : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∀ v : B.domain,
        IntegrableOn (fun R => ⟪Γ (deriv φ R • Q (v : K) + (φ R / R) • Q (B v)) +
          (φ R / R) • M R v, u R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        IntegrableOn (fun R => ⟪φ R • Q (v : K), f R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        ∫ R in Set.Ioo 0 ρ, ⟪Γ (deriv φ R • Q (v : K) + (φ R / R) • Q (B v)) +
          (φ R / R) • M R v, u R⟫_ℂ = ∫ R in Set.Ioo 0 ρ, ⟪φ R • Q (v : K), f R⟫_ℂ) :
    ∫⁻ R in Set.Ioo 0 (ρ / 2), ENNReal.ofReal (‖u R‖ ^ 2 / R) < ⊤ := by
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ → B.domain →ₗ[ℂ] K, ∀ R v, M' R v = Q.symm (M R v) :=
    ⟨fun R => (Q.symm.toLinearEquiv.toLinearMap).comp (M R), fun _ _ => rfl⟩
  have hMb' : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain, ‖M' R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖) := by
    intro R hR v
    rw [hM', LinearIsometryEquiv.norm_map]
    exact hMb R hR v
  have hMc' : ∀ v : B.domain, ContinuousOn (fun R => M' R v) (Set.Ioo 0 ρ) := by
    intro v
    simp only [hM']
    exact Q.symm.continuous.comp_continuousOn (hMc v)
  have hu' : MemLp (fun R => Q.symm (u R)) 2 (volume.restrict (Set.Ioo 0 ρ)) :=
    (Q.symm.toContinuousLinearEquiv : K →L[ℂ] K).comp_memLp' hu
  have hf' : MemLp (fun R => Q.symm (f R)) 2 (volume.restrict (Set.Ioo 0 ρ)) :=
    (Q.symm.toContinuousLinearEquiv : K →L[ℂ] K).comp_memLp' hf
  have hW' : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∀ v : B.domain,
        IntegrableOn (fun R => ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M' R v, Q.symm (u R)⟫_ℂ) (Set.Ioo 0 ρ) ∧
        IntegrableOn (fun R => ⟪φ R • (v : K), Q.symm (f R)⟫_ℂ) (Set.Ioo 0 ρ) ∧
        ∫ R in Set.Ioo 0 ρ, ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M' R v, Q.symm (u R)⟫_ℂ =
          ∫ R in Set.Ioo 0 ρ, ⟪φ R • (v : K), Q.symm (f R)⟫_ℂ := by
    intro φ hφ hc hs v
    have hL : (fun R => ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
        (φ R / R) • M' R v, Q.symm (u R)⟫_ℂ) =
        fun R => ⟪Γ (deriv φ R • Q (v : K) + (φ R / R) • Q (B v)) +
          (φ R / R) • M R v, u R⟫_ℂ := by
      funext R
      rw [hM']
      exact transport_lhs Γ Q hQΓ _ _ _ _ _ _
    have hR : (fun R => ⟪φ R • (v : K), Q.symm (f R)⟫_ℂ) =
        fun R => ⟪φ R • Q (v : K), f R⟫_ℂ := by
      funext R
      exact transport_rhs Q _ _ _
    rw [hL, hR]
    exact hW φ hφ hc hs v
  have key := Input2B4Header536.radial_inverse_mass B hB β hβ hgap Γ hΓiso hΓsq hΓdom hanti
    ρ δ hρ hδ hp M' hMb' hMc' (fun R => Q.symm (u R)) (fun R => Q.symm (f R)) hu' hf' hW'
  simpa only [LinearIsometryEquiv.norm_map] using key

end Input2B4HeaderConj545
