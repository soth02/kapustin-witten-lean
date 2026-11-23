import MassAdapters1539
import Input2NFamily1537
import Input2B4Pointwise530
import Input2B4Scalar533
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace Input2B4Mass1539
theorem same_function_mass {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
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
    (hW : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 ρ →
      ∀ v : B.domain,
        IntegrableOn (fun R => ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        IntegrableOn (fun R => ⟪φ R • (v : K), f R⟫_ℂ) (Set.Ioo 0 ρ) ∧
        ∫ R in Set.Ioo 0 ρ, ⟪Γ (deriv φ R • (v : K) + (φ R / R) • B v) +
          (φ R / R) • M R v, u R⟫_ℂ = ∫ R in Set.Ioo 0 ρ, ⟪φ R • (v : K), f R⟫_ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hT : ‖T‖ ≤ 1)
    (hMb : ∀ R ∈ Set.Ioo 0 ρ, ∀ v : B.domain,
      ‖M R v‖ ≤ δ * (‖B v‖ + ‖(v : K)‖))
    (hMc : ∀ v : B.domain, ContinuousOn (fun R => M R v) (Set.Ioo 0 ρ))
    (hp : 1 ≤ 2 * (β - δ * (β + 1))) :
    ∫⁻ R in Set.Ioo 0 (ρ / 2), ENNReal.ofReal (‖u R‖ ^ 2 / R) < ⊤ := by
  obtain ⟨N₀, _, hb₀, _, huniq, _⟩ :=
    Input2NFamily1537.adjoint_family_l2 B δ β hδ hβ.le T hT hTdom ρ hρ M hMb hMc
  have hb : ∀ R ∈ Set.Ioo 0 ρ, ‖N R‖ ≤ δ * (β + 1) := by
    intro R hR
    rw [huniq N hN R hR]
    exact hb₀ R hR
  obtain ⟨hgloc, _⟩ := Input2NFamilyConsumer1537.same_function_primitive
    B Γ hΓiso hΓsq hΓdom hanti β hβ T hTdom hTB hTs ρ hρ M N hN u f hu hf
    δ hδ hT hMb hMc hW
  obtain ⟨x, hx, hxT, G₀, hG₀, hfull₀, hinc⟩ :=
    Input2NFamilyConsumer1537.rough_energy_consumer
      B Γ hΓiso hΓsq hΓdom hanti β hβ T hTdom hTB hTs ρ hρ M N hN u f hu hf
      δ hδ hT hMb hMc hW
  let g : ℝ → K := fun R => Γ (T (f R)) - ((β / R : ℝ) : ℂ) • u R -
    ((1 / R : ℝ) : ℂ) • Γ (N R (u R))
  let G := G₀ ∩ {R | x R = T (u R)}
  obtain ⟨hG, hfull⟩ := common_endpoints ρ G₀ (fun R => x R = T (u R)) hG₀ hfull₀ hxT
  apply Input2B4Scalar533.mass_of_unweighted_energy ρ (2 * (β - δ * (β + 1))) hρ hp
    (fun R => (⟪u R, T (u R)⟫_ℂ).re) (fun R => 2 * (⟪u R, g R⟫_ℂ).re)
    (fun R => ‖u R‖ ^ 2) (fun R => 2 * ‖u R‖ * ‖f R‖) G hG hfull
  · intro a c ha hac hc
    have hsub : Set.Ioo a c ⊆ Set.Ioo 0 ρ :=
      fun R hR => ⟨ha.trans hR.1, hR.2.trans hc⟩
    exact density_integrable (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hgloc a c ha hac hc)
  · intro a ha c hc hac
    have hi := hinc a ha.1 c hc.1 hac
    rw [ha.2, hc.2] at hi
    exact hi
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with R hR
    simpa only [g, neg_mul] using
      Input2B4Pointwise530.pointwise_comparison T Γ (N R) hT hΓiso β (δ * (β + 1))
        R hR.1 (hb R hR) (u R) (f R)
  · intro R _
    exact sq_nonneg _
  · exact norm_square_integrable hu
  · intro R _
    positivity
  · exact product_integrable hu hf
  · intro R _
    exact abs_le.mpr (Input2B4Pointwise530.energy_bound T hT (u R))
end Input2B4Mass1539