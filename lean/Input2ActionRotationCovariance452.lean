import Input2TangentialCovariance451
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped BigOperators

namespace Input2ActionRotationCovariance452

theorem action_rotation_covariance (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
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
    (f g : Euc3 → CValue) (q p : Euc3)
    (hp0 : p 0 = c * q 0 - s * q 1) (hp1 : p 1 = s * q 0 + c * q 1) (hp2 : p 2 = q 2)
    (hgp : g p = Wc (f q))
    (hg0 : fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 0 1)) =
        (c : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 0 1))) -
          (s : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 1 1))))
    (hg1 : fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 1 1)) =
        (s : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 0 1))) +
          (c : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 1 1))))
    (hg2 : fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 2 1)) =
        Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 2 1)))) :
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

  -- Wc additivity, from the accepted real-linearity lemma wc_mix with t = u = 1.
  have hadd (x y : CValue) : Wc (x + y) = Wc x + Wc y := by
    simpa using Input2B2Join439.wc_mix c s hcs D hD Gr hGr Wc hWc 1 1 x y
  -- The rotated base point and the base point as explicit triples (proof-internal only).
  have hn : (fun i => p i) = (![c * q 0 - s * q 1, s * q 0 + c * q 1, q 2] : Fin 3 → ℝ) := by
    funext i
    fin_cases i <;> simp [hp0, hp1, hp2]
  have hq : (fun i => q i) = (![q 0, q 1, q 2] : Fin 3 → ℝ) := by
    funext i
    fin_cases i <;> simp
  -- First-order part: the accepted finite tangential covariance, fed the rotated jet.
  have hfirst :
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => p i) j
          (fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
      Wc (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
    have hT := Input2TangentialCovariance451.tangential_covariance c s hcs D hD Gr hGr Wc hWc
      hprin (q 0) (q 1) (q 2)
      (fun i => fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)))
    rw [hn, hq, ← hT]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hg0, hg1, hg2]
  -- Zeroth-order part: the accepted model zeroth-order covariance at the literal heights.
  have hzero :
      -Input2ActualRadialClifford268.radialGamma (fun j => p j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => p j)
          ((p 2)⁻¹ + p 2) ((p 2)⁻¹) (p 0) (p 1) (g p)) - g p =
      Wc (-Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (f q)) - f q) := by
    have hZ := Input2B2Join439.model_zeroth_order_rotation_covariance c s hcs D hD Gr hGr Wc hWc
      hprin hpot (q 0) (q 1) (q 2) ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (f q)
    rw [hn, hq, hp0, hp1, hp2, hgp]
    exact hZ
  -- Combine: T - G - v = T + (-G - v), then Wc additivity.
  have key : ∀ A B C A' B' C' : CValue, A = Wc A' → -B - C = Wc (-B' - C') →
      A - B - C = Wc (A' - B' - C') := by
    intro A B C A' B' C' h1 h2
    have e1 : A - B - C = A + (-B - C) := by abel
    have e2 : A' - B' - C' = A' + (-B' - C') := by abel
    rw [e1, e2, h1, h2, hadd]
  exact key _ _ _ _ _ _ hfirst hzero

end Input2ActionRotationCovariance452
