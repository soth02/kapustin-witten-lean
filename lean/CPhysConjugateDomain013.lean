import CPhysData

set_option autoImplicit false
noncomputable section
namespace KWCPhysConjugateDomain013
open KWCPhys363

noncomputable def conjugateProfile (g : P) : P := fun h k => star (g h k)
noncomputable def conjugateVector (v : C24) : C24 := fun k => star (v k)

theorem conjugateProfile_involutive (g : P) :
    conjugateProfile (conjugateProfile g) = g := by
  ext h k
  simp [conjugateProfile]

theorem phase_neg (n : ℤ) (phi : ℝ) : phase (-n) phi = star (phase n phi) := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

theorem mv_conjugate (B : Mat24) (v : C24) :
    mv B (conjugateVector v) = conjugateVector (mv B v) := by
  ext i
  simp [mv, conjugateVector, Complex.star_def, map_sum, map_mul]

theorem reconstruction_conjugate (n : ℤ) (g : P) (h : Height) (phi : ℝ) :
    KWCPhys363.reconstruction (-n) (conjugateProfile g) h phi =
      conjugateVector (KWCPhys363.reconstruction n g h phi) := by
  unfold reconstruction
  calc
    mv (U phi) (fun k => phase (-n) phi * conjugateProfile g h k) =
        mv (U phi) (conjugateVector (fun k => phase n phi * g h k)) := by
      apply congrArg (mv (U phi))
      funext k
      change phase (-n) phi * star (g h k) = star (phase n phi * g h k)
      simp [phase_neg, star_mul, mul_comm]
    _ = conjugateVector (mv (U phi) (fun k => phase n phi * g h k)) :=
      mv_conjugate (U phi) _

theorem domain_conjugate (n : ℤ) (g : P) (hg : Dn n g) :
    Dn (-n) (conjugateProfile g) := by
  rcases hg with ⟨⟨F, hF, hagree⟩, epsilon, hepsilon, hcollar⟩
  constructor
  · refine ⟨fun z => conjugateVector (F z), ?_, ?_⟩
    · simpa [Function.comp_def, conjugateVector] using
        hF.continuousLinearMap_comp
          (starL' ℝ : C24 ≃L[ℝ] C24).toContinuousLinearMap
    · intro h phi
      change conjugateVector (F (spherePoint h phi)) =
        reconstruction (-n) (conjugateProfile g) h phi
      rw [hagree, reconstruction_conjugate]
  · refine ⟨epsilon, hepsilon, ?_⟩
    intro h hh
    ext k
    have hk := congrFun (hcollar h hh) k
    simp [conjugateProfile, hk]

theorem domain_conjugate_iff (n : ℤ) (g : P) :
    KWCPhys363.Dn (-n) (conjugateProfile g) ↔ KWCPhys363.Dn n g := by
  constructor
  · intro hg
    simpa only [neg_neg, conjugateProfile_involutive] using
      domain_conjugate (-n) (conjugateProfile g) hg
  · exact domain_conjugate n g

end KWCPhysConjugateDomain013
