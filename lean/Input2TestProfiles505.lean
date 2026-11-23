import Input2MeridianLiteral451
import Input2MovingGamma270
import Input2OrbitProfile505
import Input2TestProfileU502
import Input2MeridianAB502

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff BigOperators

namespace Input2TestProfiles505

theorem test_profiles_minus (ξ τ : ℝ → ℝ) {δ : ℝ}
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
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (b θ : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (p : Euc3)
    (hp0 : p 0 = Real.sqrt (1 - b ^ 2) * Real.cos θ)
    (hp1 : p 1 = Real.sqrt (1 - b ^ 2) * Real.sin θ) (hp2 : p 2 = b) :
    p ∈ Metric.sphere (0 : Euc3) 1 ∧ 0 < p 2 ∧
    Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p) = ξ b • φ ∧
    Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
            (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => p j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
            ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p)) -
        (τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p) =
    deriv ξ b • A b φ + ξ b • B b φ := by
  have hs : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hnorm : ‖p‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hp0, hp1, hp2, mul_pow]
    have he : (Real.sqrt (1 - b ^ 2)) ^ 2 * (Real.cos θ) ^ 2 +
        (Real.sqrt (1 - b ^ 2)) ^ 2 * (Real.sin θ) ^ 2 + b ^ 2 = 1 := by
      rw [Real.sq_sqrt hs]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [he, Real.sqrt_one]
  refine ⟨mem_sphere_zero_iff_norm.mpr hnorm, ?_, ?_, ?_⟩
  · rw [hp2]; exact hb.1
  · exact Input2TestProfileU502.test_profile_minus ξ τ hδ hδξ hτ1 Wcs k φ G hG
      W hW0 hWadd hW b θ p hp0 hp1 hp2
  · let q : Euc3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2), 0, b]
    have hq0 : q 0 = Real.sqrt (1 - b ^ 2) := by simp [q]
    have hq1 : q 1 = 0 := by simp [q]
    have hq2 : q 2 = b := by simp [q]
    rw [Input2OrbitProfile505.orbit_profile_minus ξ τ hξ hδ hτ hτ0
      Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG W hW0 hWadd hW
      b θ hb p q hp0 hp1 hp2 hq0 hq1 hq2]
    exact Input2MeridianAB502.meridian_ab_minus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1
      Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k φ G hG κ hκ
      A B hAeq hBform b hb q hq0 hq1 hq2

theorem test_profiles_plus (ξ τ : ℝ → ℝ) {δ : ℝ}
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
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (b θ : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (p : Euc3)
    (hp0 : p 0 = Real.sqrt (1 - b ^ 2) * Real.cos θ)
    (hp1 : p 1 = Real.sqrt (1 - b ^ 2) * Real.sin θ) (hp2 : p 2 = b) :
    p ∈ Metric.sphere (0 : Euc3) 1 ∧ 0 < p 2 ∧
    Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p) = ξ b • φ ∧
    Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
            (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => p j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
            ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p)) -
        (τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p) =
    deriv ξ b • A b φ + ξ b • B b φ := by
  have hs : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hnorm : ‖p‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hp0, hp1, hp2, mul_pow]
    have he : (Real.sqrt (1 - b ^ 2)) ^ 2 * (Real.cos θ) ^ 2 +
        (Real.sqrt (1 - b ^ 2)) ^ 2 * (Real.sin θ) ^ 2 + b ^ 2 = 1 := by
      rw [Real.sq_sqrt hs]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    rw [he, Real.sqrt_one]
  refine ⟨mem_sphere_zero_iff_norm.mpr hnorm, ?_, ?_, ?_⟩
  · rw [hp2]; exact hb.1
  · exact Input2TestProfileU502.test_profile_plus ξ τ hδ hδξ hτ1 Wcs k φ G hG
      W hW0 hWadd hW b θ p hp0 hp1 hp2
  · let q : Euc3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2), 0, b]
    have hq0 : q 0 = Real.sqrt (1 - b ^ 2) := by simp [q]
    have hq1 : q 1 = 0 := by simp [q]
    have hq2 : q 2 = b := by simp [q]
    rw [Input2OrbitProfile505.orbit_profile_plus ξ τ hξ hδ hτ hτ0
      Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG W hW0 hWadd hW
      b θ hb p q hp0 hp1 hp2 hq0 hq1 hq2]
    exact Input2MeridianAB502.meridian_ab_plus ξ τ hξ hξs hδ hδξ hτ hτ0 hτ1
      Dcs hDcs Grcs hGrcs Wcs hWcs D' hD' Ag hAg gc hgc k φ G hG κ hκ
      A B hAeq hBform b hb q hq0 hq1 hq2

end Input2TestProfiles505
