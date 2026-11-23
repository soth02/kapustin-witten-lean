import ProfileStrong1471
import ProfileWeakTranspose
import Input2MeridianAb443
import Input2MeridianBContinuous458
import Input2ComplexPotDecomp458

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace
open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2MeridianStrongProfile467

theorem meridian_strong_profile (gc : CValue → CValue) (κ μ : ℂ)
    (A A' Ainv Ainv' B : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAdeq : ∀ b : ℝ, A' b = (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAinveq : ∀ b : ℝ, Ainv b = (Real.sqrt (1 - b ^ 2))⁻¹ •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAinv'eq : ∀ b : ℝ, Ainv' b = (b / Real.sqrt (1 - b ^ 2) ^ 3) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hBform : ∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ)
    (hinv : ContinuousOn A (Set.Ioo (0 : ℝ) 1) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv b (A b z) = z) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, A b (Ainv b z) = z) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ainv (Ainv' b) b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv' b z = -Ainv b (A' b (Ainv b z))))
    (hB2 : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : CValue,
      ⟪B b x, y⟫_ℂ - ⟪x, B b y⟫_ℂ = ⟪A' b x, y⟫_ℂ)
    (hMex : ∃ M : ℝ → CValue →L[ℝ] CValue,
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue,
        M b z = μ • Ainv b z - B b (Ainv b z) + A' b (Ainv b z)) ∧
      ContinuousOn M (Set.Ioo (0 : ℝ) 1))
    (v : ℝ → CValue)
    (hv : LocallyIntegrableOn v (Set.Ioo (0 : ℝ) 1))
    (hL2 : IntegrableOn (fun b => ‖v b‖ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hpair : ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 → ∀ φ : CValue,
        ∫ b, ⟪(deriv ξ b) • A b φ + (ξ b) • B b φ, v b⟫_ℂ =
          ∫ b, ⟪(ξ b) • φ, μ • v b⟫_ℂ) :
    ∃ V V' : ℝ → CValue,
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (V' b) b) ∧
      (∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (V' b) + B b (V b) = μ • V b) ∧
      (∀ᵐ b ∂(volume : Measure ℝ), b ∈ Set.Ioo (0 : ℝ) 1 → v b = V b) ∧
      IntegrableOn (fun b => ‖V b‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
  -- (a) continuity of the literal B on (0,1)
  have hBc : ContinuousOn B (Set.Ioo (0 : ℝ) 1) :=
    Input2MeridianBContinuous458.meridian_B_continuousOn gc κ
      (fun n g2 h p q z => Input2ComplexPotDecomp458.complexPot_param_decomposition n g2 h p q z)
      B hBform
  -- (b) skewness of A and A'
  obtain ⟨-, hA, -, hA'⟩ := Input2MeridianAb443.meridian_ab A A' hAeq hAdeq
  -- (c) continuity of A' on the open interval only
  have hA'c : ContinuousOn A' (Set.Ioo (0 : ℝ) 1) := by
    rw [show A' = fun b => (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp
        (Input2MovingGamma270.principalCLM 2)) from funext hAdeq]
    apply ContinuousOn.smul _ continuousOn_const
    apply continuousOn_id.div
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
    intro b hb
    change Real.sqrt (1 - b ^ 2) ≠ 0
    have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    exact ne_of_gt (Real.sqrt_pos.2 hp)
  -- (d) vector weak identity from the separated pairing
  have hweak := Input2ProfileWeak456.profile_weak_transpose A B A' v μ hinv.1 hBc hA'c
    hA hA' hB2 hv hpair
  -- (e) differentiable representative
  obtain ⟨M, hMeq, hMc⟩ := hMex
  obtain ⟨hAc, hL, hR, hAinvd, hAinv'⟩ := hinv
  obtain ⟨V, V', hVd, hVe, hae⟩ := Input2ProfileStrong456.profile_weak_to_strong
    A B A' Ainv Ainv' M v μ hAc hL hR hAinvd hAinv' hMeq hMc hv hweak
  refine ⟨V, V', hVd, hVe, hae, ?_⟩
  -- (f) square integrability transfers along the a.e. equality on (0,1)
  have hres : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), v b = V b :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hae
  refine hL2.congr_fun_ae ?_
  filter_upwards [hres] with b hb
  rw [hb]

end Input2MeridianStrongProfile467
