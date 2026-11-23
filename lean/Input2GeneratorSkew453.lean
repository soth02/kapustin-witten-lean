import Input2CValueGenerator407

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped InnerProductSpace

/-! Auxiliary lemmas for `Input2GeneratorSkew453.generator_skew` (card Input2GeneratorSkew453,
job input2-genskew-1468-2ddc5d). The namespace `GeneratorSkew1468Aux` is module-unique. Every
lemma is about the explicit operators of the frozen statement; no skewness, pairing or analytic
premise is assumed. -/
namespace GeneratorSkew1468Aux

/-- Real skewness of the literal generator telescope `Ag` for the real coordinate pairing
`KWA3TransverseSymmetry.pairing u v = ∑ r, ∑ k, u r k * v r k` (A3TransverseSymmetry.lean:75).
`D' v = (0, -2 v₂, 2 v₁)` is skew on `ℝ³`, and the slot maps `(w₁, w₂) ↦ (-w₂, w₁)`,
`(w₅, w₆) ↦ (-w₆, w₅)` are skew. -/
theorem ag_pairing_skew
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (u v : Fin 8 → Vec) :
    KWA3TransverseSymmetry.pairing (Ag u) v = -KWA3TransverseSymmetry.pairing u (Ag v) := by
  have d0 : ∀ a : Vec, D' a 0 = 0 := fun a => by rw [hD']; rfl
  have d1 : ∀ a : Vec, D' a 1 = -2 * a 2 := fun a => by rw [hD']; rfl
  have d2 : ∀ a : Vec, D' a 2 = 2 * a 1 := fun a => by rw [hD']; rfl
  have r0 : ∀ w : Fin 8 → Vec, Ag w 0 = D' (w 0) := fun w => by rw [hAg]; rfl
  have r1 : ∀ w : Fin 8 → Vec, Ag w 1 = D' (w 1) - w 2 := fun w => by rw [hAg]; rfl
  have r2 : ∀ w : Fin 8 → Vec, Ag w 2 = D' (w 2) + w 1 := fun w => by rw [hAg]; rfl
  have r3 : ∀ w : Fin 8 → Vec, Ag w 3 = D' (w 3) := fun w => by rw [hAg]; rfl
  have r4 : ∀ w : Fin 8 → Vec, Ag w 4 = D' (w 4) := fun w => by rw [hAg]; rfl
  have r5 : ∀ w : Fin 8 → Vec, Ag w 5 = D' (w 5) - w 6 := fun w => by rw [hAg]; rfl
  have r6 : ∀ w : Fin 8 → Vec, Ag w 6 = D' (w 6) + w 5 := fun w => by rw [hAg]; rfl
  have r7 : ∀ w : Fin 8 → Vec, Ag w 7 = D' (w 7) := fun w => by rw [hAg]; rfl
  have hp : ∀ x y : Fin 8 → Vec, KWA3TransverseSymmetry.pairing x y =
      ∑ r : Fin 8, ∑ k : Fin 3, x r k * y r k := fun _ _ => rfl
  simp only [hp, Fin.sum_univ_eight, Fin.sum_univ_three, r0, r1, r2, r3, r4, r5, r6, r7,
    Pi.sub_apply, Pi.add_apply, d0, d1, d2]
  ring

end GeneratorSkew1468Aux

namespace Input2GeneratorSkew453

theorem generator_skew
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (z w : CValue) :
    ⟪gc z, w⟫_ℂ = -⟪z, gc w⟫_ℂ := by
  have hskew := GeneratorSkew1468Aux.ag_pairing_skew D' hD' Ag hAg
  apply Complex.ext
  · simp only [Complex.neg_re, KWPairPrincipal314.inner_re, hgc,
      KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify, hskew]
    ring
  · simp only [Complex.neg_im, KWPairPrincipal314.inner_im, hgc,
      KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify, hskew]
    ring

end Input2GeneratorSkew453
