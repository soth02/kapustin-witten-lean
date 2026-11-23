import WeakLinearODE1445

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2ProfileStrong456

theorem profile_weak_to_strong {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F]
    (A B A' Ainv Ainv' M : ℝ → F →L[ℝ] F) (v : ℝ → F) (μ : ℂ)
    (hAc : ContinuousOn A (Set.Ioo (0 : ℝ) 1))
    (hL : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : F, Ainv b (A b z) = z)
    (hR : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : F, A b (Ainv b z) = z)
    (hAinvd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ainv (Ainv' b) b)
    (hAinv' : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : F, Ainv' b z = -Ainv b (A' b (Ainv b z)))
    (hMeq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : F,
      M b z = μ • Ainv b z - B b (Ainv b z) + A' b (Ainv b z))
    (hMc : ContinuousOn M (Set.Ioo (0 : ℝ) 1))
    (hv : LocallyIntegrableOn v (Set.Ioo (0 : ℝ) 1))
    (hweak : ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 →
        ∫ b, deriv ξ b • A b (v b) =
          -∫ b, ξ b • (μ • v b - B b (v b) + A' b (v b))) :
    ∃ V V' : ℝ → F,
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (V' b) b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (V' b) + B b (V b) = μ • V b) ∧
      (∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo (0 : ℝ) 1 → v b = V b) := by
  classical
  have hw := Input2WeakODE402.WeakLinearODE1445.locallyIntegrableOn_clm_apply A hAc v hv
  have h : ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ b, deriv ξ b • A b (v b) = -∫ b, ξ b • M b (A b (v b)) := by
    intro ξ hξ hc hs
    rw [hweak ξ hξ hc hs]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun b => by
      by_cases hb : b ∈ Set.Ioo (0 : ℝ) 1
      · simp only [hMeq b hb, hL b hb]
      · have hz : ξ b = 0 := by
          by_contra hn
          exact hb (hs (subset_closure (Function.mem_support.mpr hn)))
        simp only [hz, zero_smul]
  obtain ⟨W, _, hWd, hWe⟩ := Input2WeakODE402.weak_linear_ode_C1
    (by norm_num : (0 : ℝ) < 1) M hMc (fun b => A b (v b)) hw h
  refine ⟨fun b => Ainv b (W b),
    fun b => Ainv' b (W b) + Ainv b (M b (W b)), ?_, ?_, ?_⟩
  · intro b hb
    exact (hAinvd b hb).clm_apply (hWd b hb)
  · intro b hb
    rw [map_add, hAinv' b hb, map_neg, hR b hb, hR b hb, hMeq b hb]
    abel
  · filter_upwards [hWe] with b hb hbI
    rw [← hb hbI, hL b hbI]

end Input2ProfileStrong456
