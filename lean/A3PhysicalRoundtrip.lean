import A3ActualAlignedUniqueness

/-! Finite coordinate transport back to the physical competitor class.
Actual one-form Jacobians are retained, and equality is only asserted on H.
No regularity, integrability, field equation or inverse-operator input occurs. -/
noncomputable section
namespace KWA3PhysicalRoundtrip
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWA1Operator
open scoped ContDiff

/-- The opposite direction to `inverse_correction_roundtrip`: a physical
field is recovered after forward alignment and its actual inverse pullback. -/
theorem inverse_after_aligned (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (v : Correction) :
    inverseCorrection d s (alignedCorrection d s v) = v := by
  let F := alignment d s
  let H := Function.invFun F
  have hF : Function.Bijective F := hg.2.1
  have hHi : Function.Injective H := (Function.rightInverse_invFun hF.surjective).injective
  have hH : Function.Bijective H := ⟨hHi,Function.invFun_surjective hF.injective⟩
  have hback : Function.invFun H = F :=
    Function.invFun_eq_of_injective_of_rightInverse hHi (Function.leftInverse_invFun hF.injective)
  have hFs : ContDiff ℝ (∞ : WithTop ℕ∞) F := hg.2.2.2.2.1
  have hHs : ContDiff ℝ (∞ : WithTop ℕ∞) H := hg.2.2.2.2.2.1
  apply Prod.ext <;> funext p
  · have he := KWTargetBentBoundaryPullback.inverse_pullback H v.1 p hH
      (hHs.differentiable (by simp) p)
      (by simpa only [hback] using hFs.differentiable (by simp) (H p))
    simpa only [hback] using he
  · have he := KWTargetBentBoundaryPullback.inverse_pullback H v.2 p hH
      (hHs.differentiable (by simp) p)
      (by simpa only [hback] using hFs.differentiable (by simp) (H p))
    simpa only [hback] using he

/-- Pullback respects actual EqOn whenever its evaluation map preserves H.
The Jacobian itself need not be invertible for this implication. -/
theorem correction_pullback_eqOn (F : Point → Point)
    (hF : Set.MapsTo F halfSpace halfSpace) (u v : Correction)
    (huv : AgreeOnHalfSpace u v) :
    AgreeOnHalfSpace (correctionPullback F u) (correctionPullback F v) := by
  intro p hp
  have he := huv (hF hp)
  apply Prod.ext <;> ext i k
  · change (∑ j : Fin 4, (fderiv ℝ F p (coordinateVector i)) j * u.1 (F p) j k) = _
    simp only [correctionValue] at he
    simp only [oneFormPullback,correctionPullback,correctionValue]
    have ha : u.1 (F p) = v.1 (F p) := congrArg Prod.fst he
    rw [ha]
  · change (∑ j : Fin 4, (fderiv ℝ F p (coordinateVector i)) j * u.2 (F p) j k) = _
    simp only [correctionValue] at he
    simp only [oneFormPullback,correctionPullback,correctionValue]
    have hb : u.2 (F p) = v.2 (F p) := congrArg Prod.snd he
    rw [hb]

/-- Aligned equality implies the target's physical EqOn, with no extra
boundary conditions and no equality required outside the half-space. -/
theorem aligned_agreement_implies_physical (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u v : Correction)
    (huv : AgreeOnHalfSpace (alignedCorrection d s u) (alignedCorrection d s v)) :
    AgreeOnHalfSpace u v := by
  have hH : Set.MapsTo (Function.invFun (alignment d s)) halfSpace halfSpace := by
    intro p hp
    change 0 < Function.invFun (alignment d s) p 3
    rwa [inverse_alignment_height d s hg.2.1.surjective p]
  have he := correction_pullback_eqOn _ hH (alignedCorrection d s u) (alignedCorrection d s v) huv
  change AgreeOnHalfSpace (inverseCorrection d s (alignedCorrection d s u))
    (inverseCorrection d s (alignedCorrection d s v)) at he
  simpa only [inverse_after_aligned d s hg u,inverse_after_aligned d s hg v] using he

end KWA3PhysicalRoundtrip
