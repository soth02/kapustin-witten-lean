import Input2MeridianAction450
import Input2MeridianCutoff449
import Input2TypeKMeridian447
import Input2TypeKTest441
import FibreIdentityJet1455
import FibreRotationSmooth1451

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff BigOperators

namespace Input2MeridianLiteral451

theorem meridian_action_literal_minus (ξ τ : ℝ → ℝ) {δ : ℝ}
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
    (x : Euc3) (hx0 : 0 < x 0) (hx1 : x 1 = 0) (hx : x 0 ^ 2 + x 2 ^ 2 = 1) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => x j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
          ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) ((τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x)) -
      (τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x =
    deriv ξ (x 2) •
        (-(((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 φ))) +
      ξ (x 2) • (-((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - ((k : ℂ) * Complex.I) • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - ((k : ℂ) * Complex.I) • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ) := by 
  obtain ⟨hSv, hS0, hS1, hS2⟩ :=
    Input2MeridianCutoff449.meridian_cutoff_fderiv ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1 x hx1 hx
  obtain ⟨hW10, hWs⟩ := Input2FibreJet447.fibre_rotation_identity_jet
    Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc φ
  have hWsm := Input2TypeKTest441.fibre_rotation_contDiff Dcs hDcs Grcs hGrcs Wcs hWcs
  have hWd := (hWsm φ).differentiable (by simp) (1, 0)
  obtain ⟨hGx, hG0, hG2, hG1⟩ := Input2TypeKMeridian447.typek_meridian_fderiv
    Wcs k φ (gc φ) hWd hW10 hWs G hG x hx0 hx1
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y : Euc3 => y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  have hp : ContDiff ℝ ∞ (fun y : Euc3 => y 0 ^ 2 + y 1 ^ 2) :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have hSd : DifferentiableAt ℝ (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) x :=
    ((hτ.comp hp).mul (hξ.comp (hc 2))).differentiable (by simp) x
  have hGd : DifferentiableAt ℝ G x := by
    have he : G = _ := funext hG
    rw [he]
    exact ((Input2TypeKTest441.typek_test_contDiffOn Wcs hWsm k φ).1.contDiffAt
      ((isOpen_lt continuous_const hp.continuous).mem_nhds
        (by change 0 < x 0 ^ 2 + x 1 ^ 2; rw [hx1]; nlinarith))).differentiableAt (by simp)
  have hM := Input2MeridianAction450.meridian_action
    (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) G φ
    (gc φ - ((k : ℂ) * Complex.I) • φ) x hx1 hSd hGd hS0 hS1 hGx hG0 hG2 hG1
  exact hM.trans (by simpa only [hSv, hS2])


theorem meridian_action_literal_plus (ξ τ : ℝ → ℝ) {δ : ℝ}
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
    (x : Euc3) (hx0 : 0 < x 0) (hx1 : x 1 = 0) (hx : x 0 ^ 2 + x 2 ^ 2 = 1) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => x j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
          ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) ((τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x)) -
      (τ (x 0 ^ 2 + x 1 ^ 2) * ξ (x 2)) • G x =
    deriv ξ (x 2) •
        (-(((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 φ))) +
      ξ (x 2) • (-((((x 0)⁻¹ : ℝ) : ℂ) •
            (((x 0 : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ + ((k : ℂ) * Complex.I) • φ)) +
              ((x 2 : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ + ((k : ℂ) * Complex.I) • φ)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => x j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => x j)
              ((x 2)⁻¹ + x 2) ((x 2)⁻¹) (x 0) (x 1) φ) - φ) := by 
  obtain ⟨hSv, hS0, hS1, hS2⟩ :=
    Input2MeridianCutoff449.meridian_cutoff_fderiv ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1 x hx1 hx
  obtain ⟨hW10, hWs⟩ := Input2FibreJet447.fibre_rotation_identity_jet
    Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc φ
  have hWsm := Input2TypeKTest441.fibre_rotation_contDiff Dcs hDcs Grcs hGrcs Wcs hWcs
  have hWd := (hWsm φ).differentiable (by simp) (1, 0)
  obtain ⟨hGx, hG0, hG2, hG1⟩ := Input2TypeKMeridian447.typek_meridian_fderiv_plus
    Wcs k φ (gc φ) hWd hW10 hWs G hG x hx0 hx1
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y : Euc3 => y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  have hp : ContDiff ℝ ∞ (fun y : Euc3 => y 0 ^ 2 + y 1 ^ 2) :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have hSd : DifferentiableAt ℝ (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) x :=
    ((hτ.comp hp).mul (hξ.comp (hc 2))).differentiable (by simp) x
  have hGd : DifferentiableAt ℝ G x := by
    have he : G = _ := funext hG
    rw [he]
    exact ((Input2TypeKTest441.typek_test_contDiffOn Wcs hWsm k φ).2.contDiffAt
      ((isOpen_lt continuous_const hp.continuous).mem_nhds
        (by change 0 < x 0 ^ 2 + x 1 ^ 2; rw [hx1]; nlinarith))).differentiableAt (by simp)
  have hM := Input2MeridianAction450.meridian_action
    (fun y : Euc3 => τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) G φ
    (gc φ + ((k : ℂ) * Complex.I) • φ) x hx1 hSd hGd hS0 hS1 hGx hG0 hG2 hG1
  exact hM.trans (by simpa only [hSv, hS2])


end Input2MeridianLiteral451
