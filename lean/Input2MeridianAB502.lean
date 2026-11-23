import Input2MeridianLiteral451
import Input2MovingGamma270

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff BigOperators

namespace Input2MeridianAB502

theorem meridian_ab_minus (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξs : tsupport ξ ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (κ : ℂ) (hκ : κ = (k : ℂ) * Complex.I)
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
    (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (x : Euc3)
    (hx0 : x 0 = Real.sqrt (1 - b ^ 2)) (hx1 : x 1 = 0) (hx2 : x 2 = b) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => x j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
          ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) ((τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x)) -
      (τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x =
    deriv ξ b • A b φ + ξ b • B b φ := by
  have hs : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hxpos : 0 < x 0 := by rw [hx0]; exact Real.sqrt_pos.2 hs
  have hxs : x 0 ^ 2 + x 2 ^ 2 = 1 := by
    rw [hx0, hx2, Real.sq_sqrt (le_of_lt hs)]
    ring
  have hcoord : (fun j => x j) = (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ) := by
    funext j
    fin_cases j <;> simp [hx0, hx1, hx2]
  rw [Input2MeridianLiteral451.meridian_action_literal_minus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1
    Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k φ G hG x hxpos hx1 hxs]
  simp only [hx0, hx1, hx2, hcoord, hAeq, hBform, hκ,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Input2MovingGamma270.principalCLM_apply, Complex.coe_smul, neg_smul,
    sub_neg_eq_add]
  rfl


theorem meridian_ab_plus (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξs : tsupport ξ ⊆ Set.Ioo 0 1)
    (hδ : 0 < δ) (hδξ : ∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
    (hτ1 : ∀ s : ℝ, δ ≤ s → τ s = 1)
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (κ : ℂ) (hκ : κ = -((k : ℂ) * Complex.I))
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
    (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (x : Euc3)
    (hx0 : x 0 = Real.sqrt (1 - b ^ 2)) (hx1 : x 1 = 0) (hx2 : x 2 = b) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => x j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
          ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) ((τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x)) -
      (τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x =
    deriv ξ b • A b φ + ξ b • B b φ := by
  have hs : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hxpos : 0 < x 0 := by rw [hx0]; exact Real.sqrt_pos.2 hs
  have hxs : x 0 ^ 2 + x 2 ^ 2 = 1 := by
    rw [hx0, hx2, Real.sq_sqrt (le_of_lt hs)]
    ring
  have hcoord : (fun j => x j) = (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ) := by
    funext j
    fin_cases j <;> simp [hx0, hx1, hx2]
  rw [Input2MeridianLiteral451.meridian_action_literal_plus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1
    Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k φ G hG x hxpos hx1 hxs]
  simp only [hx0, hx1, hx2, hcoord, hAeq, hBform, hκ,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Input2MovingGamma270.principalCLM_apply, Complex.coe_smul, neg_smul,
    sub_neg_eq_add]
  rfl


end Input2MeridianAB502
