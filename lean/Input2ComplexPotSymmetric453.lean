import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped InnerProductSpace

namespace Input2ComplexPotSymmetric453

theorem complexPot_symmetric (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z w : CValue) :
    ⟪Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z, w⟫_ℂ =
      ⟪z, Input2ChargeOnePotentialClifford269.complexPot n g2 h p q w⟫_ℂ := by
  apply Complex.ext
  · simp only [KWPairPrincipal314.inner_re, Input2ChargeOnePotentialClifford269.complexPot,
      KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify,
      KWA3TransverseSymmetry.reconstructedPotential_symmetric]
  · simp only [KWPairPrincipal314.inner_im, Input2ChargeOnePotentialClifford269.complexPot,
      KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify,
      KWA3TransverseSymmetry.reconstructedPotential_symmetric]

theorem model_term_symmetric (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z w : CValue) :
    ⟪-Input2ActualRadialClifford268.radialGamma n
        (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z) - z, w⟫_ℂ =
      ⟪z, -Input2ActualRadialClifford268.radialGamma n
        (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q w) - w⟫_ℂ := by
  have hV := eq_neg_of_add_eq_zero_left
    (Input2ChargeOnePotentialClifford269.complexPot_anticomm n g2 h p q w)
  rw [inner_sub_left, inner_neg_left, Input2ActualRadialClifford268.radialGamma_skew,
    neg_neg, complexPot_symmetric, hV, inner_neg_right, inner_sub_right]
  rw [inner_neg_right]

end Input2ComplexPotSymmetric453
