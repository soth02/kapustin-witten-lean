import Input2NFamily1537
import B4EnergyConsumer1529
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Input2NFamilyConsumer1537
theorem same_function_primitive {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (B : K →ₗ.[ℂ] K) (Γ : K →L[ℂ] K) (hΓiso : ∀ x : K, ‖Γ x‖ = ‖x‖)
    (hΓsq : ∀ x : K, Γ (Γ x) = -x)
    (hΓdom : ∀ v : B.domain, Γ (v : K) ∈ B.domain)
    (hanti : ∀ v : B.domain, B ⟨Γ (v : K), hΓdom v⟩ = -Γ (B v))
    (β : ℝ) (hβ : 0 < β) (T : K →L[ℂ] K)
    (hTdom : ∀ w : K, ∃ hw : T w ∈ B.domain, B ⟨T w, hw⟩ = (β : ℂ) • w)
    (hTB : ∀ v : B.domain, T (B v) = (β : ℂ) • (v : K))
    (hTs : ∀ w₁ w₂ : K, ⟪T w₁, w₂⟫_ℂ = ⟪w₁, T w₂⟫_ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (M : ℝ → B.domain →ₗ[ℂ] K) (N : ℝ → K →L[ℂ] K)
    (hN : ∀ R ∈ Set.Ioo 0 ρ, ∀ (w : K) (hw : T w ∈ B.domain) (y : K),
      ⟪w, N R y⟫_ℂ = ⟪M R ⟨T w, hw⟩, y⟫_ℂ)
    (u f : ℝ → K) (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 ρ)))
    (δ : ℝ) (hδ : 0 ≤ δ) (hT : ‖T‖ ≤ 1)
    (hMb : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain,
      ‖M R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (hMc : ∀ v : B.domain, ContinuousOn (fun R => M R v) (Set.Ioo 0 ρ))
    (hW : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∀ v : B.domain,
        IntegrableOn (fun R => ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        IntegrableOn (fun R => ⟪φ R • (v : K), f R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        ∫ R in Set.Ioo 0 ρ, ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ = ∫ R in Set.Ioo 0 ρ, ⟪φ R • (v : K), f R⟫_ℂ) :
    (∀ a c : ℝ, 0 < a → a < c → c < ρ →
      MemLp (fun R => Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R - ((1 / R : ℝ) : ℂ) • Γ (N R (u R))) 2 (volume.restrict (Set.Ioo a c))) ∧
    ∃ x : ℝ → K, ContinuousOn x (Set.Ioo 0 ρ) ∧
      (∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), x R = T (u R)) ∧
      ∀ s t : ℝ, 0 < s → s < t → t < ρ →
        x t - x s = ∫ R in s..t, Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R - ((1 / R : ℝ) : ℂ) • Γ (N R (u R)) := by
  have hn := Input2NFamily1537.same_family_memLp B δ β hδ hβ.le T hT hTdom
    ρ hρ M hMb hMc N hN u hu
  exact Input2B4Primitive1529.same_function_primitive
    B Γ hΓiso hΓsq hΓdom hanti β hβ T hTdom hTB hTs ρ hρ M N hN u f hu hf hn hW

theorem rough_energy_consumer {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (B : K →ₗ.[ℂ] K) (Γ : K →L[ℂ] K) (hΓiso : ∀ x : K, ‖Γ x‖ = ‖x‖)
    (hΓsq : ∀ x : K, Γ (Γ x) = -x)
    (hΓdom : ∀ v : B.domain, Γ (v : K) ∈ B.domain)
    (hanti : ∀ v : B.domain, B ⟨Γ (v : K), hΓdom v⟩ = -Γ (B v))
    (β : ℝ) (hβ : 0 < β) (T : K →L[ℂ] K)
    (hTdom : ∀ w : K, ∃ hw : T w ∈ B.domain, B ⟨T w, hw⟩ = (β : ℂ) • w)
    (hTB : ∀ v : B.domain, T (B v) = (β : ℂ) • (v : K))
    (hTs : ∀ w₁ w₂ : K, ⟪T w₁, w₂⟫_ℂ = ⟪w₁, T w₂⟫_ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (M : ℝ → B.domain →ₗ[ℂ] K) (N : ℝ → K →L[ℂ] K)
    (hN : ∀ R ∈ Set.Ioo 0 ρ, ∀ (w : K) (hw : T w ∈ B.domain) (y : K),
      ⟪w, N R y⟫_ℂ = ⟪M R ⟨T w, hw⟩, y⟫_ℂ)
    (u f : ℝ → K) (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 ρ)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 ρ)))
    (δ : ℝ) (hδ : 0 ≤ δ) (hT : ‖T‖ ≤ 1)
    (hMb : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain,
      ‖M R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (hMc : ∀ v : B.domain, ContinuousOn (fun R => M R v) (Set.Ioo 0 ρ))
    (hW : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∀ v : B.domain,
        IntegrableOn (fun R => ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        IntegrableOn (fun R => ⟪φ R • (v : K), f R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        ∫ R in Set.Ioo 0 ρ, ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ = ∫ R in Set.Ioo 0 ρ, ⟪φ R • (v : K), f R⟫_ℂ) :
    ∃ x : ℝ → K, ContinuousOn x (Set.Ioo 0 ρ) ∧
      (∀ᵐ R ∂(volume.restrict (Set.Ioo 0 ρ)), x R = T (u R)) ∧
      ∃ G : Set ℝ, G ⊆ Set.Ioo 0 ρ ∧ volume (Set.Ioo 0 ρ \ G) = 0 ∧
        ∀ a ∈ G, ∀ c ∈ G, a < c →
          (⟪u c, x c⟫_ℂ).re - (⟪u a, x a⟫_ℂ).re =
            ∫ R in a..c, 2 * (⟪u R, Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
              ((1 / R : ℝ) : ℂ) • Γ (N R (u R))⟫_ℂ).re := by
  have hn := Input2NFamily1537.same_family_memLp B δ β hδ hβ.le T hT hTdom
    ρ hρ M hMb hMc N hN u hu
  exact Input2B4Primitive1529.rough_energy_consumer
    B Γ hΓiso hΓsq hΓdom hanti β hβ T hTdom hTB hTs ρ hρ M N hN u f hu hf hn hW

end Input2NFamilyConsumer1537
