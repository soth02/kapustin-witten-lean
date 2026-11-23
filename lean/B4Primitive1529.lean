import Input2B4Yeq534
import VectorWeak534
import Input2Gloc
import WeakAC533
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Input2B4Primitive1529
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
    (hn : MemLp (fun R => N R (u R)) 2 (volume.restrict (Set.Ioo 0 ρ)))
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
  have hui : IntegrableOn u (Set.Ioo 0 ρ) := hu.integrable (by norm_num)
  have hti : IntegrableOn (fun R => T (u R)) (Set.Ioo 0 ρ) :=
    (T.comp_memLp' hu).integrable (by norm_num)
  have hul := hui.locallyIntegrableOn
  have htl := hti.locallyIntegrableOn
  obtain ⟨hgi, hgl⟩ := Input2B4Gloc535.g_local Γ T β ρ u f
    (fun R => N R (u R)) hu hf hn
  refine ⟨hgi, ?_⟩
  apply Input2WeakAC533.ac_of_weak_deriv ρ hρ (fun R => T (u R)) _ htl hgl
  apply Input2B4Vec534.vector_weak_of_scalar ρ _ _ htl hgl
  intro w φ hφ hc hs
  exact (Input2B4Yeq534.weak_Y_equation B Γ hΓiso hΓsq hΓdom hanti β hβ T
    hTdom hTB hTs ρ M N hN u f hul hW w φ hφ hc hs).2.2

end Input2B4Primitive1529
