import Input2MeridianLiteral451
import Input2ActionCovarianceDiff457
import Input2CoreCircleCommuteAll475
import Input2AngularFullActionLinearity336
import Input2TestCovariance493

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff BigOperators

namespace Input2ActionOrbit494

/-- Scalar seam: if `exp b • A = B` and `a + b = 0` then `A = exp a • B`. -/
theorem exp_smul_cancel (a b : ℂ) (hab : a + b = 0) (A B : CValue)
    (h : Complex.exp b • A = B) : A = Complex.exp a • B := by
  rw [← h, smul_smul, ← Complex.exp_add, hab, Complex.exp_zero, one_smul]

/-- Radius invariance of the circle action on the first two coordinates. -/
theorem orbit_radius (θ : ℝ) (q p : Euc3)
    (hp0 : p 0 = Real.cos θ * q 0 - Real.sin θ * q 1)
    (hp1 : p 1 = Real.sin θ * q 0 + Real.cos θ * q 1) :
    p 0 ^ 2 + p 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [hp0, hp1]
  linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Off-axis differentiability of the literal minus test (literal-1464 lines 65-80 route). -/
theorem test_differentiableAt_minus (ξ τ : ℝ → ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (hτ : ContDiff ℝ ∞ τ)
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
    (x : Euc3) (hx : 0 < x 0 ^ 2 + x 1 ^ 2) :
    DifferentiableAt ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) x := by
  have hWsm := Input2TypeKTest441.fibre_rotation_contDiff Dcs hDcs Grcs hGrcs Wcs hWcs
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
      ((isOpen_lt continuous_const hp.continuous).mem_nhds hx)).differentiableAt (by simp)
  exact hSd.smul hGd

/-- Off-axis differentiability of the literal plus test (conjugate phase, same route). -/
theorem test_differentiableAt_plus (ξ τ : ℝ → ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (hτ : ContDiff ℝ ∞ τ)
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
    (x : Euc3) (hx : 0 < x 0 ^ 2 + x 1 ^ 2) :
    DifferentiableAt ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) x := by
  have hWsm := Input2TypeKTest441.fibre_rotation_contDiff Dcs hDcs Grcs hGrcs Wcs hWcs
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
      ((isOpen_lt continuous_const hp.continuous).mem_nhds hx)).differentiableAt (by simp)
  exact hSd.smul hGd

theorem action_orbit_minus (ξ τ : ℝ → ℝ) {δ : ℝ}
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
    (θ : ℝ) (q p : Euc3) (hq : 0 < q 0 ^ 2 + q 1 ^ 2)
    (hp0 : p 0 = Real.cos θ * q 0 - Real.sin θ * q 1)
    (hp1 : p 1 = Real.sin θ * q 0 + Real.cos θ * q 1) (hp2 : p 2 = q 2) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => p j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
          ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p)) -
      (τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p =
    Complex.exp (-((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) •
      Wcs (Real.cos θ) (Real.sin θ)
        ((∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
              (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) q
                ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => q j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
              ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) ((τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q)) -
          (τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hpr : 0 < p 0 ^ 2 + p 1 ^ 2 := by rw [orbit_radius θ q p hp0 hp1]; exact hq
  have huq := test_differentiableAt_minus ξ τ hξ hτ Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG q hq
  have hup := test_differentiableAt_minus ξ τ hξ hτ Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG p hpr
  have hcov := Input2ActionCovarianceDiff457.action_covariance_of_differentiable
    (Real.cos θ) (Real.sin θ) hcs (Dcs (Real.cos θ) (Real.sin θ)) (hDcs _ _)
    (Grcs (Real.cos θ) (Real.sin θ)) (hGrcs _ _) (Wcs (Real.cos θ) (Real.sin θ)) (hWcs _ _)
    (Input2CValueRotation407.cvalue_principal_rotation_covariance (Real.cos θ) (Real.sin θ) hcs
      (Dcs (Real.cos θ) (Real.sin θ)) (hDcs _ _) (Grcs (Real.cos θ) (Real.sin θ)) (hGrcs _ _)
      (Wcs (Real.cos θ) (Real.sin θ)) (hWcs _ _))
    (fun a b e g2 h p q z => Input2CValuePotential410.cvalue_potential_rotation_covariance
      (Real.cos θ) (Real.sin θ) hcs
      (Dcs (Real.cos θ) (Real.sin θ)) (hDcs _ _) (Grcs (Real.cos θ) (Real.sin θ)) (hGrcs _ _)
      (Wcs (Real.cos θ) (Real.sin θ)) (hWcs _ _) a b e g2 h p q z)
    (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) q huq
    (fun y : Euc3 => Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) • ((τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y))
    (fun y => (Input2TestCovariance493.test_covariance_minus ξ τ hδ hτ0 Dcs hDcs Grcs hGrcs Wcs hWcs
      k φ G hG θ y
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.cos θ * y 0 + Real.sin θ * y 1, -Real.sin θ * y 0 + Real.cos θ * y 1, y 2] : Fin 3 → ℝ))
      rfl (by change -Real.sin θ * y 0 + Real.cos θ * y 1 = _; ring) rfl).symm)
    p hp0 hp1 hp2
  have hlin := (Input2AngularFullActionLinearity336.full_action_add_smul
    (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y)
    (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
    (Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) hup hup).2
  exact exp_smul_cancel (-((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) (neg_add_cancel _) _ _ (hlin.symm.trans hcov.2)

theorem action_orbit_plus (ξ τ : ℝ → ℝ) {δ : ℝ}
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
    (θ : ℝ) (q p : Euc3) (hq : 0 < q 0 ^ 2 + q 1 ^ 2)
    (hp0 : p 0 = Real.cos θ * q 0 - Real.sin θ * q 1)
    (hp1 : p 1 = Real.sin θ * q 0 + Real.cos θ * q 1) (hp2 : p 2 = q 2) :
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
          (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => p j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
          ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) ((τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p)) -
      (τ (p 0 ^ 2 + p 1 ^ 2) * ξ (p 2)) • G p =
    Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) •
      Wcs (Real.cos θ) (Real.sin θ)
        ((∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
              (fderiv ℝ (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) q
                ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => q j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
              ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) ((τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q)) -
          (τ (q 0 ^ 2 + q 1 ^ 2) * ξ (q 2)) • G q) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hpr : 0 < p 0 ^ 2 + p 1 ^ 2 := by rw [orbit_radius θ q p hp0 hp1]; exact hq
  have huq := test_differentiableAt_plus ξ τ hξ hτ Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG q hq
  have hup := test_differentiableAt_plus ξ τ hξ hτ Dcs hDcs Grcs hGrcs Wcs hWcs k φ G hG p hpr
  have hcov := Input2ActionCovarianceDiff457.action_covariance_of_differentiable
    (Real.cos θ) (Real.sin θ) hcs (Dcs (Real.cos θ) (Real.sin θ)) (hDcs _ _)
    (Grcs (Real.cos θ) (Real.sin θ)) (hGrcs _ _) (Wcs (Real.cos θ) (Real.sin θ)) (hWcs _ _)
    (Input2CValueRotation407.cvalue_principal_rotation_covariance (Real.cos θ) (Real.sin θ) hcs
      (Dcs (Real.cos θ) (Real.sin θ)) (hDcs _ _) (Grcs (Real.cos θ) (Real.sin θ)) (hGrcs _ _)
      (Wcs (Real.cos θ) (Real.sin θ)) (hWcs _ _))
    (fun a b e g2 h p q z => Input2CValuePotential410.cvalue_potential_rotation_covariance
      (Real.cos θ) (Real.sin θ) hcs
      (Dcs (Real.cos θ) (Real.sin θ)) (hDcs _ _) (Grcs (Real.cos θ) (Real.sin θ)) (hGrcs _ _)
      (Wcs (Real.cos θ) (Real.sin θ)) (hWcs _ _) a b e g2 h p q z)
    (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) q huq
    (fun y : Euc3 => Complex.exp (-((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) • ((τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y))
    (fun y => (Input2TestCovariance493.test_covariance_plus ξ τ hδ hτ0 Dcs hDcs Grcs hGrcs Wcs hWcs
      k φ G hG θ y
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.cos θ * y 0 + Real.sin θ * y 1, -Real.sin θ * y 0 + Real.cos θ * y 1, y 2] : Fin 3 → ℝ))
      rfl (by change -Real.sin θ * y 0 + Real.cos θ * y 1 = _; ring) rfl).symm)
    p hp0 hp1 hp2
  have hlin := (Input2AngularFullActionLinearity336.full_action_add_smul
    (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y)
    (fun y : Euc3 => (τ (y 0 ^ 2 + y 1 ^ 2) * ξ (y 2)) • G y) p
    (Complex.exp (-((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I))) hup hup).2
  exact exp_smul_cancel ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) (-((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) (add_neg_cancel _) _ _ (hlin.symm.trans hcov.2)

end Input2ActionOrbit494
