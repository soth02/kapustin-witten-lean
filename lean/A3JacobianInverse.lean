import A3WeakCoordinateMeasure
import A1JetCoefficients

noncomputable section
namespace KWA3JacobianInverse
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy
open KWAlignedAugmentedSource KWA3WeakCoordinateMeasure
open scoped ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

/-- Actual derivative matrices of a diffeomorphism and its inverse multiply
in the order needed to remove the output pullback. -/
theorem jacobian_inverse_right (F H : Point → Point)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (hleft : Function.LeftInverse H F) (hright : Function.RightInverse H F) (p : Point) :
    jacobian F p * jacobian H (F p) = 1 := by
  have he : (fun q => F (H q)) = id := funext hright
  have hd : (fderiv ℝ F p).comp (fderiv ℝ H (F p)) = ContinuousLinearMap.id ℝ Point := by
    have hh := ((hF.differentiable (by simp) (H (F p))).hasFDerivAt.comp (F p)
      (hH.differentiable (by simp) (F p)).hasFDerivAt).fderiv
    change fderiv ℝ (fun q => F (H q)) (F p) = _ at hh
    rw [he,hleft p] at hh
    simpa using hh.symm
  have hex (v : Point) : ∑ j : Fin 4, v j • coordinateVector j = v := by
    ext i
    simp [coordinateVector,Pi.single_apply,Finset.sum_apply,Pi.smul_apply]
  ext a i
  have hh := congrArg (fun L : Point →L[ℝ] Point => L (coordinateVector i)) hd
  change fderiv ℝ F p (fderiv ℝ H (F p) (coordinateVector i)) = coordinateVector i at hh
  rw [← hex (fderiv ℝ H (F p) (coordinateVector i)),map_sum] at hh
  have hc := congrFun hh a
  simpa [jacobian,Matrix.mul_apply,map_smul,Finset.sum_apply,Pi.smul_apply,
    coordinateVector,Pi.single_apply,Matrix.one_apply,mul_comm,eq_comm] using hc

/-- The literal alignment is a diffeomorphism under its existing geometry clauses. -/
theorem alignment_jacobian_inverse_right (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    jacobian (alignment d s) p *
      jacobian (Function.invFun (alignment d s)) (alignment d s p) = 1 :=
  jacobian_inverse_right _ _ hg.2.2.2.2.1 hg.2.2.2.2.2.1
    (Function.leftInverse_invFun hg.2.1.injective)
    (Function.rightInverse_invFun hg.2.1.surjective) p

end KWA3JacobianInverse
