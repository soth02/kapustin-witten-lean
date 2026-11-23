import Input2EquatorRemainderAgree477
import Input2EquatorCollarPackage470
import Input2EquatorAlphaQuartic468
import EquatorHelCollar469

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology
open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2EquatorHelLiteral477

theorem equator_hel_literal (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z)
    (κ μ : ℂ)
    (A B : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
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
    (V V' : ℝ → CValue)
    (hVd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (V' b) b)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (V' b) + B b (V b) = μ • V b)
    (hL2 : IntegrableOn (fun b => ‖V b‖ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    {L : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n => ∫ t, ((((ε n)⁻¹ * deriv ψ (t / ε n)) : ℝ) : ℂ) *
      ⟪V t, A t (V t)⟫_ℂ) atTop (nhds 0) := by
  obtain ⟨α0, hα0⟩ := Input2EquatorCollarPackage470.equator_alpha_exists
  obtain ⟨R, hRform⟩ := Input2EquatorCollarPackage470.equator_R_exists μ B α0
  have hα := Input2EquatorAlphaQuartic468.equator_alpha_quartic α0 hα0
  obtain ⟨hRc, KR, hRK⟩ := Input2EquatorRemainderAgree477.equator_remainder_bounded
    gc hgadd hgsmul κ μ B hBform α0 hα0 R hRform (δ := 1 / 2) (by norm_num) (by norm_num)
  have hcollar := Input2EquatorCollarPackage470.equator_collar_of_eq
    μ A B hAeq α0 R hRform V V' heq (δ := 1 / 2) (by norm_num)
  have hAK := (Input2MeridianAb443.meridian_ab A
    (fun b => (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    hAeq (fun _ => rfl)).1
  exact Input2EquatorHelCollar469.equator_hel_of_collar A zero_le_one hAK α0 hα R
    (by norm_num) (by norm_num) hRc hRK V V' hVd hcollar hL2 ψ hψ hψ0 hψ1 hL ε hε0 hεlim

end Input2EquatorHelLiteral477
