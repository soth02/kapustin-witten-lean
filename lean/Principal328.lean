import Export644R277
import A3TransverseSymmetry

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace KWPairPrincipal314
open KWSzaHtail258 KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWA3StaticTimeSplit KWA3TransverseSymmetry

noncomputable def reSlots (z : CValue) : Fin 8 → Vec := fun r k => (z (r,k)).re
noncomputable def imSlots (z : CValue) : Fin 8 → Vec := fun r k => (z (r,k)).im
noncomputable def complexify (a b : Fin 8 → Vec) : CValue :=
  fun rk => (a rk.1 rk.2 : ℂ) + Complex.I * (b rk.1 rk.2 : ℂ)

/-- Literal definition from Pairing312, with the signed normalize and j.succ. -/
noncomputable def principal (j : Fin 3) (z : CValue) : CValue :=
  complexify
    (normalize (orderedRows 0 0 0 0 (connectionJets j.succ (reSlots z))
      (higgsJets j.succ (reSlots z))))
    (normalize (orderedRows 0 0 0 0 (connectionJets j.succ (imSlots z))
      (higgsJets j.succ (imSlots z))))

theorem principal_real_symbol (j : Fin 3) (z : CValue) :
    principal j z = complexify
      (matrixAction (spatialSymbol j) (reSlots z))
      (matrixAction (spatialSymbol j) (imSlots z)) := by
  unfold principal
  rw [← normalized_spatial_symbol, ← normalized_spatial_symbol]

theorem reSlots_complexify (a b : Fin 8 → Vec) :
    reSlots (complexify a b) = a := by
  funext r k
  simp [reSlots, complexify]

theorem imSlots_complexify (a b : Fin 8 → Vec) :
    imSlots (complexify a b) = b := by
  funext r k
  simp [imSlots, complexify]

/-- Conjugate-first convention: the real part is the sum of two real pairings. -/
theorem inner_re (z w : CValue) :
    (⟪z, w⟫_ℂ).re = pairing (reSlots z) (reSlots w) +
      pairing (imSlots z) (imSlots w) := by
  simp [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type,
    pairing, reSlots, imSlots, Complex.mul_re, Finset.sum_add_distrib, mul_comm]

/-- The imaginary cross-pairings have the order forced by conjugating z. -/
theorem inner_im (z w : CValue) :
    (⟪z, w⟫_ℂ).im = pairing (reSlots z) (imSlots w) -
      pairing (imSlots z) (reSlots w) := by
  simp [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type,
    pairing, reSlots, imSlots, Complex.mul_im, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sub_eq_add_neg, Finset.sum_neg_distrib,
    mul_comm, add_comm]

theorem spatial_pairing_skew (j : Fin 3) (a b : Fin 8 → Vec) :
    pairing (matrixAction (spatialSymbol j) a) b =
      -pairing a (matrixAction (spatialSymbol j) b) := by
  simpa only [packed_inner] using spatialSymbol_inner_skew j a b

theorem principal_skew (j : Fin 3) (z w : CValue) :
    ⟪principal j z, w⟫_ℂ = -⟪z, principal j w⟫_ℂ := by
  apply Complex.ext
  · simp only [Complex.neg_re, inner_re, principal_real_symbol,
      reSlots_complexify, imSlots_complexify, spatial_pairing_skew]
    ring
  · simp only [Complex.neg_im, inner_im, principal_real_symbol,
      reSlots_complexify, imSlots_complexify, spatial_pairing_skew]
    ring

/-- Identical literal CORE-PAIRING principal clause; no supplied skew premise. -/
example (j : Fin 3) (z w : CValue) :
    ⟪principal j z, w⟫_ℂ = -⟪z, principal j w⟫_ℂ := principal_skew j z w

end KWPairPrincipal314
