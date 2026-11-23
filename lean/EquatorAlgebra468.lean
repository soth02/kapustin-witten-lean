import Input2MeridianAb443
import Input2ComplexPotDecomp458

set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
namespace Input2EquatorRemainder468

theorem sqrt_pos_on {δ b : ℝ} (hδ : δ < 1) (hb : b ∈ Set.Icc (0 : ℝ) δ) :
    0 < Real.sqrt (1 - b ^ 2) := by
  apply Real.sqrt_pos.2
  nlinarith [hb.1, hb.2]

theorem root_quotient {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (Real.sqrt (1 - b ^ 2) - 1) / b = -b / (1 + Real.sqrt (1 - b ^ 2)) := by
  have hs : (Real.sqrt (1 - b ^ 2)) ^ 2 = 1 - b ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hd : 1 + Real.sqrt (1 - b ^ 2) ≠ 0 := by
    positivity
  apply (div_eq_div_iff (ne_of_gt hb) hd).2
  nlinarith

theorem T_principal_zero (z : CValue) :
    Input2MeridianAb443.T (KWPairPrincipal314.principal 0 z) =
      KWPairPrincipal314.principal 2 z := by
  have ha := Input2ActualRadialClifford268.principal_anticomm 2 0 z
  have hs := Input2ActualRadialClifford268.principal_anticomm 0 0
    (KWPairPrincipal314.principal 2 z)
  simp only [show (2 : Fin 3) ≠ 0 by decide, if_false] at ha
  simp only [ite_true] at hs
  have he : KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal 0 z) =
      -KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 z) :=
    eq_neg_of_add_eq_zero_left ha
  change KWPairPrincipal314.principal 0
    (KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal 0 z)) = _
  rw [he, ← neg_one_smul ℂ, KWLeibSmul359.principal_smul, neg_one_smul]
  have hh : KWPairPrincipal314.principal 0
      (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 z)) =
      -KWPairPrincipal314.principal 2 z := by
    have : (2 : ℂ) • (KWPairPrincipal314.principal 0
      (KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 z)) +
      KWPairPrincipal314.principal 2 z) = 0 := by
      rw [smul_add, two_smul, hs]
      module
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp this).resolve_left (by norm_num))
  rw [hh, neg_neg]

theorem radial_meridian (r b : ℝ) (z : CValue) :
    Input2ActualRadialClifford268.radialGamma ![r, 0, b] z =
      (r : ℂ) • KWPairPrincipal314.principal 0 z +
      (b : ℂ) • KWPairPrincipal314.principal 2 z := by
  simp [Input2ActualRadialClifford268.radialGamma, Fin.sum_univ_three]

theorem leading_formula (z : CValue) :
    Input2ActualRadialClifford268.radialGamma ![0, 0, 1]
      (Input2ChargeOnePotentialClifford269.complexPot ![0,0,0] 1 1 1 0 z) =
    Input2MeridianAb443.T (KWPairPrincipal314.principal 0
      (Input2ChargeOnePotentialClifford269.complexPot ![0,0,0] 1 0 0 0 z +
       Input2ChargeOnePotentialClifford269.complexPot ![0,0,0] 0 1 1 0 z)) := by
  rw [Input2ComplexPotDecomp458.complexPot_param_decomposition, radial_meridian,
    T_principal_zero]
  simp

end Input2EquatorRemainder468
