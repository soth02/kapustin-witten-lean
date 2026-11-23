import Input2ActualAngularPrincipal268
import B2Join1450
import Mathlib.Tactic.Module

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped BigOperators

namespace Input2TangentialCovariance451

theorem tangential_covariance (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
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
    (a b e : ℝ) (w : Fin 3 → CValue) :
    (∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC
        (![c * a - s * b, s * a + c * b, e] : Fin 3 → ℝ) j
        ((![(c : ℂ) • Wc (w 0) - (s : ℂ) • Wc (w 1), (s : ℂ) • Wc (w 0) + (c : ℂ) • Wc (w 1),
          Wc (w 2)] : Fin 3 → CValue) j)) =
      Wc (∑ i : Fin 3, Input2ActualAngularPrincipal268.tangentialC
        (![a, b, e] : Fin 3 → ℝ) i (w i)) := by
  have hadd (x y : CValue) : Wc (x + y) = Wc x + Wc y := by
    simpa using Input2B2Join439.wc_mix c s hcs D hD Gr hGr Wc hWc 1 1 x y
  have hsmul (t : ℝ) (x : CValue) : Wc ((t : ℂ) • x) = (t : ℂ) • Wc x := by
    simpa using Input2B2Join439.wc_mix c s hcs D hD Gr hGr Wc hWc t 0 x x
  have hneg (x y : CValue) := Input2B2Join439.wc_neg_sub c s hcs D hD Gr hGr Wc hWc x y
  have hgamma (x : CValue) :
      Wc (Input2ActualRadialClifford268.radialGamma ![a,b,e] x) =
      Input2ActualRadialClifford268.radialGamma ![c*a-s*b,s*a+c*b,e] (Wc x) :=
    Input2B2Join439.wc_gamma_covariance c s hcs D hD Gr hGr Wc hWc hprin a b e x
  have gadd (n : Fin 3 → ℝ) (x y : CValue) :
      Input2ActualRadialClifford268.radialGamma n (x+y) =
      Input2ActualRadialClifford268.radialGamma n x + Input2ActualRadialClifford268.radialGamma n y := by
    simp only [Input2ActualRadialClifford268.radialGamma, KWLeibSmul359.principal_add,
      smul_add, Finset.sum_add_distrib]
  have gsmul (n : Fin 3 → ℝ) (t : ℂ) (x : CValue) :
      Input2ActualRadialClifford268.radialGamma n (t • x) =
      t • Input2ActualRadialClifford268.radialGamma n x := by
    simp only [Input2ActualRadialClifford268.radialGamma, KWLeibSmul359.principal_smul,
      Finset.smul_sum, smul_comm t]
  have pneg (j : Fin 3) (x : CValue) : KWPairPrincipal314.principal j (-x) =
      -KWPairPrincipal314.principal j x := by
    simpa only [neg_one_smul] using KWLeibSmul359.principal_smul j (-1 : ℂ) x
  have gneg (n : Fin 3 → ℝ) (x : CValue) :
      Input2ActualRadialClifford268.radialGamma n (-x) =
      -Input2ActualRadialClifford268.radialGamma n x := by
    simpa only [neg_one_smul] using gsmul n (-1 : ℂ) x
  have hc : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hcs
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Input2ActualAngularPrincipal268.tangentialC]
  rw [hadd, hadd]
  rw [hneg, hneg, hneg, hsmul, hsmul, hsmul, hgamma, hgamma, hgamma,
    (hprin (w 0)).1, (hprin (w 1)).2.1, (hprin (w 2)).2.2]
  simp only [sub_eq_add_neg, KWLeibSmul359.principal_add,
    KWLeibSmul359.principal_smul, pneg, gadd, gsmul, gneg]
  push_cast
  match_scalars <;> first
    | (solve | ring)
    | (solve | linear_combination (a : ℂ) * hc)
    | (solve | linear_combination -(a : ℂ) * hc)
    | (solve | linear_combination (b : ℂ) * hc)
    | (solve | linear_combination -(b : ℂ) * hc)


end Input2TangentialCovariance451
