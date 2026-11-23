import CValuePotentialRows1445

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra KWA3TransverseSymmetry
  Input2ChargeOnePotentialClifford269

namespace Input2CValuePotential410

theorem cvalue_potential_rotation_covariance (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (a b e g2 h p q : ℝ) (z : CValue) :
    complexPot ![c * a - s * b, s * a + c * b, e] g2 h (c * p - s * q) (s * p + c * q) (Wc z) =
      Wc (complexPot ![a, b, e] g2 h p q z) := by
  have realCov (w : Fin 8 → Vec) :
      reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h
          (c * p - s * q) (s * p + c * q) (Gr w) =
        Gr (reconstructedPotential ![a, b, g2] h p q w) := by
    funext r
    fin_cases r
    · exact RealRows.potential_rotation_covariance_row0 c s hcs D hD Gr hGr a b g2 h p q w
    · exact RealRows.potential_rotation_covariance_row1 c s hcs D hD Gr hGr a b g2 h p q w
    · exact RealRows.potential_rotation_covariance_row2 c s hcs D hD Gr hGr a b g2 h p q w
    · exact RealRows.potential_rotation_covariance_row3 c s hcs D hD Gr hGr a b g2 h p q w
    · exact RealRows.potential_rotation_covariance_row4 c s hcs D hD Gr hGr a b g2 h p q w
    · exact RealRows.potential_rotation_covariance_row5 c s hcs D hD Gr hGr a b g2 h p q w
    · exact RealRows.potential_rotation_covariance_row6 c s hcs D hD Gr hGr a b g2 h p q w
    · exact RealRows.potential_rotation_covariance_row7 c s hcs D hD Gr hGr a b g2 h p q w
  rw [complexPot, hWc z, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify, hWc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [realCov, realCov, complexPot, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify]

  rfl

end Input2CValuePotential410
