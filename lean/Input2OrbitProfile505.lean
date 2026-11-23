import Input2MeridianLiteral451
import Input2ActionOrbit494

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff BigOperators

namespace Input2OrbitProfile505

theorem orbit_profile_minus (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hδ : 0 < δ)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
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
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (b θ : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (p q : Euc3)
    (hp0 : p 0 = Real.sqrt (1 - b ^ 2) * Real.cos θ)
    (hp1 : p 1 = Real.sqrt (1 - b ^ 2) * Real.sin θ) (hp2 : p 2 = b)
    (hq0 : q 0 = Real.sqrt (1 - b ^ 2)) (hq1 : q 1 = 0) (hq2 : q 2 = b) :
    Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
            (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => p j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
            ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p)) -
        (τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p) =
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) ((τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q)) -
      (τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q := by
  have hbpos : 0 < 1 - b ^ 2 := by
    have := hb.1
    have := hb.2
    nlinarith
  have hq : 0 < q 0 ^ 2 + q 1 ^ 2 := by
    rw [hq0, hq1, Real.sq_sqrt (le_of_lt hbpos)]
    simpa using hbpos
  have hp0' : p 0 = Real.cos θ * q 0 - Real.sin θ * q 1 := by
    rw [hp0, hq0, hq1]; ring
  have hp1' : p 1 = Real.sin θ * q 0 + Real.cos θ * q 1 := by
    rw [hp1, hq0, hq1]; ring
  have hp2' : p 2 = q 2 := by rw [hp2, hq2]
  have h := Input2ActionOrbit494.action_orbit_minus ξ τ hξ hδ hτ hτ0
    Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG θ q p hq hp0' hp1' hp2'
  have hinv (z : CValue) : W (-θ) (W θ z) = z := by
    have he := congrArg (fun T : CValue →L[ℂ] CValue => T z) (hWadd (-θ) θ)
    simpa [hW0, ContinuousLinearMap.comp_apply] using he.symm
  rw [h, ← hW θ, map_smul, hinv, smul_smul, ← Complex.exp_add]
  have hexp : ((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I + -((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
  rw [hexp, Complex.exp_zero, one_smul]

theorem orbit_profile_plus (ξ τ : ℝ → ℝ) {δ : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hδ : 0 < δ)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ s : ℝ, s ≤ δ / 2 → τ s = 0)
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
    (k : ℕ) (φ : CValue) (G : Euc3 → CValue)
    (hG : ∀ y : Euc3, G y =
      ((((y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) +
          Complex.I * ((y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        Wcs (y 0 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (y 1 / Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) φ)
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW0 : W 0 = ContinuousLinearMap.id ℂ CValue)
    (hWadd : ∀ s t : ℝ, W (s + t) = (W s).comp (W t))
    (hW : ∀ (θ : ℝ) (z : CValue), W θ z = Wcs (Real.cos θ) (Real.sin θ) z)
    (b θ : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (p q : Euc3)
    (hp0 : p 0 = Real.sqrt (1 - b ^ 2) * Real.cos θ)
    (hp1 : p 1 = Real.sqrt (1 - b ^ 2) * Real.sin θ) (hp2 : p 2 = b)
    (hq0 : q 0 = Real.sqrt (1 - b ^ 2)) (hq1 : q 1 = 0) (hq2 : q 2 = b) :
    Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) •
      W (-θ) ((∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
            (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => p j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
            ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p)) -
        (τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p) =
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) ((τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q)) -
      (τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q := by
  have hbpos : 0 < 1 - b ^ 2 := by
    have := hb.1
    have := hb.2
    nlinarith
  have hq : 0 < q 0 ^ 2 + q 1 ^ 2 := by
    rw [hq0, hq1, Real.sq_sqrt (le_of_lt hbpos)]
    simpa using hbpos
  have hp0' : p 0 = Real.cos θ * q 0 - Real.sin θ * q 1 := by
    rw [hp0, hq0, hq1]; ring
  have hp1' : p 1 = Real.sin θ * q 0 + Real.cos θ * q 1 := by
    rw [hp1, hq0, hq1]; ring
  have hp2' : p 2 = q 2 := by rw [hp2, hq2]
  have h := Input2ActionOrbit494.action_orbit_plus ξ τ hξ hδ hτ hτ0
    Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG θ q p hq hp0' hp1' hp2'
  have hinv (z : CValue) : W (-θ) (W θ z) = z := by
    have he := congrArg (fun T : CValue →L[ℂ] CValue => T z) (hWadd (-θ) θ)
    simpa [hW0, ContinuousLinearMap.comp_apply] using he.symm
  rw [h, ← hW θ, map_smul, hinv, smul_smul, ← Complex.exp_add]
  have hexp : ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I + ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
  rw [hexp, Complex.exp_zero, one_smul]

end Input2OrbitProfile505
