import PoleLimitSummed1474HshellConsumer
import LiteralHbsumClosed1480
import Input2MeridianHB453
import Input2GeneratorSkew453
import Input2ComplexPotSymmetric453
import Input2MeridianAb443

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2LiteralHshell478

theorem literal_defect_zero
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (κ : ℂ) (k : ℤ)
    (hκ : κ = ((k : ℝ) : ℂ) * Complex.I)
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
    (v v' : ℝ → CValue) (μ : ℂ)
    (hvd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' b) b)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (v' b) + B b (v b) = μ • v b)
    (hL2 : IntegrableOn (fun b => ‖v b‖ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (hμ : μ.im ≠ 0)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    (hψnn : ∀ x, 0 ≤ ψ x) (hψle : ∀ x, ψ x ≤ 1)
    {L : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (nhds 0))
    (hel : Tendsto (fun n => ∫ t, ((((ε n)⁻¹ * deriv ψ (t / ε n)) : ℝ) : ℂ) *
      ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0)) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖v t‖ ^ 2) = 0 := by
  obtain ⟨A', hAdeq⟩ : ∃ A' : ℝ → CValue →L[ℝ] CValue, ∀ b : ℝ, A' b =
      (b / Real.sqrt (1 - b ^ 2)) •
        ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hAK, hA, hAd, -⟩ := Input2MeridianAb443.meridian_ab A A' hAeq hAdeq
  have hgskew := Input2GeneratorSkew453.generator_skew D' hD' Ag hAg gc hgc
  have hmodel := Input2ComplexPotSymmetric453.model_term_symmetric
  have hκ' : (starRingEnd ℂ) κ = -κ := by
    rw [hκ]
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hB : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x : CValue,
      ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ := by
    intro b hb φ
    have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    let x0 : Euc3 := (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
    have hx0 : x0 0 = Real.sqrt (1 - b ^ 2) := rfl
    have hx1 : x0 1 = 0 := rfl
    have hx2 : x0 2 = b := rfl
    have hcoords : (fun j => x0 j) = ![Real.sqrt (1 - b ^ 2), 0, b] := rfl
    have hpos : 0 < x0 0 := by rw [hx0]; exact Real.sqrt_pos.mpr hp
    have hunit : x0 0 ^ 2 + x0 2 ^ 2 = 1 := by
      rw [hx0, hx2, Real.sq_sqrt hp.le]; ring
    have H := Input2MeridianHB453.meridian_hb_literal
      D' hD' Ag hAg gc hgc hgskew hmodel κ hκ' x0 hpos hunit φ
    rw [hBform, hAdeq]
    simpa only [hx0, hx1, hx2, hcoords, ContinuousLinearMap.smul_apply] using H
  have hbsum := Input2LiteralHbsumClosed471.literal_hbsum_closed D' hD' Ag hAg gc hgc κ k hκ
    A B hAeq hBform v v' μ hvd heq hL2
  have hvc : ContinuousOn v (Set.Ioo 0 1) := fun b hb => (hvd b hb).continuousAt.continuousWithinAt
  exact Input2PoleLimitSummed460.HshellConsumer.defect_zero_of_summed_shell A B A' v v' μ
    hAd hvd hA hB heq hμ ψ hψ hψ0 hψ1 hψnn hψle hL (zero_le_one : (0 : ℝ) ≤ 1) ε ε hε0 hεlim hε0 hεlim hel hvc
    hAK hbsum

end Input2LiteralHshell478
