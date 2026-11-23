import Principal328

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace KWPairPotential330
open KWSzaHtail258 KWStaticKWAlgebra KWPrincipalSymbol
open KWA3StaticSlices KWA3StaticTimeSplit KWPairPrincipal314

/-- Complexification of the accepted actual real potential, with unchanged slots. -/
noncomputable def potential (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (z : CValue) : CValue :=
  complexify (KWA3TransverseSymmetry.potential d x (reSlots z))
    (KWA3TransverseSymmetry.potential d x (imSlots z))

/-- The two literal slot extractions of Pairing312:56-57. -/
noncomputable def valA (z : Fin 8 → Vec) : Fields := fun i => z (Fin.castAdd 4 i)
noncomputable def valB (z : Fin 8 → Vec) : Fields := fun i => z (Fin.natAdd 4 i)

theorem literal_formula (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (z : CValue) : potential d x z =
    complexify
      (normalize (orderedRows ((staticSliceBackground d).1 x)
        ((staticSliceBackground d).2 x) (valA (reSlots z)) (valB (reSlots z)) 0 0))
      (normalize (orderedRows ((staticSliceBackground d).1 x)
        ((staticSliceBackground d).2 x) (valA (imSlots z)) (valB (imSlots z)) 0 0)) := rfl

theorem real_pairing_symmetric (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (a b : Fin 8 → Vec) :
    KWA3TransverseSymmetry.pairing (KWA3TransverseSymmetry.potential d x a) b =
      KWA3TransverseSymmetry.pairing a (KWA3TransverseSymmetry.potential d x b) := by
  simpa only [KWA3TransverseSymmetry.packed_inner] using
    KWA3TransverseSymmetry.actual_potential_symmetric d x a b

/-- Conjugate-first complex Hilbert symmetry at the actual background. -/
theorem actual_potential_symmetric (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (z w : CValue) : ⟪potential d x z, w⟫_ℂ = ⟪z, potential d x w⟫_ℂ := by
  apply Complex.ext
  · simp only [inner_re, potential, reSlots_complexify, imSlots_complexify,
      real_pairing_symmetric]
  · simp only [inner_im, potential, reSlots_complexify, imSlots_complexify,
      real_pairing_symmetric]

end KWPairPotential330
