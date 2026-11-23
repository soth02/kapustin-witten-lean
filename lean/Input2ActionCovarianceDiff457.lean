import Input2RotatedFieldJet452
import Input2ActionRotationCovariance452

set_option autoImplicit false
set_option relaxedAutoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped BigOperators

namespace Input2ActionCovarianceDiff457

theorem action_covariance_of_differentiable (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (hprin : ∀ z : CValue,
      Wc (KWPairPrincipal314.principal 0 z) =
          (c : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
            (s : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
      Wc (KWPairPrincipal314.principal 1 z) =
          -(s : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
            (c : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
      Wc (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (Wc z))
    (hpot : ∀ (a b e g2 h p q : ℝ) (z : CValue),
      Input2ChargeOnePotentialClifford269.complexPot ![c * a - s * b, s * a + c * b, e] g2 h
          (c * p - s * q) (s * p + c * q) (Wc z) =
        Wc (Input2ChargeOnePotentialClifford269.complexPot ![a, b, e] g2 h p q z))
    (f : Euc3 → CValue) (q : Euc3) (hf : DifferentiableAt ℝ f q)
    (g : Euc3 → CValue)
    (hg : ∀ y : Euc3, g y = Wc (f ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ))))
    (p : Euc3) (hp0 : p 0 = c * q 0 - s * q 1) (hp1 : p 1 = s * q 0 + c * q 1)
    (hp2 : p 2 = q 2) :
    DifferentiableAt ℝ g p ∧
    (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
          (fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => p j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
          ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) (g p)) - g p =
    Wc ((∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (f q)) - f q) := by
  obtain ⟨hgd, hgp, hg0, hg1, hg2⟩ :=
    Input2RotatedFieldJet452.rotated_field_jet c s hcs D hD Gr hGr Wc hWc
      f q hf g hg p hp0 hp1 hp2
  exact ⟨hgd, Input2ActionRotationCovariance452.action_rotation_covariance
    c s hcs D hD Gr hGr Wc hWc hprin hpot f g q p hp0 hp1 hp2 hgp hg0 hg1 hg2⟩

end Input2ActionCovarianceDiff457
