import SmallBendGeometry
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual chain/product derivatives of pushed rotating fields. Neither a
derivative array nor the desired source-transport identity is a premise. -/
noncomputable section
namespace KWFrameFieldJets
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWStaticKWReconstruction (derivatives)

abbrev FrameMap := Point → Fin 4 → Fin 4 → ℝ

def rotatedField (Q : FrameMap) (A : Field) : Field :=
  fun p i => ∑ a : Fin 4, Q p i a • A p a

def pushedField (F : Point → Point) (Q : FrameMap) (A : Field) : Field :=
  fun x => rotatedField Q A (Function.invFun F x)

def productJet (Q : FrameMap) (A : Field) (p v : Point) : Fields :=
  fun i => ∑ a : Fin 4,
    ((fderiv ℝ Q p v) i a • A p a + Q p i a • (fderiv ℝ A p v) a)

theorem rotated_differentiable (Q : FrameMap) (A : Field) (p : Point)
    (hQ : DifferentiableAt ℝ Q p) (hA : DifferentiableAt ℝ A p) :
    DifferentiableAt ℝ (rotatedField Q A) p := by
  apply differentiableAt_pi.mpr
  intro i
  apply DifferentiableAt.sum
  intro a _
  exact ((differentiableAt_pi.mp (differentiableAt_pi.mp hQ i) a).smul
    (differentiableAt_pi.mp hA a))

theorem rotated_fderiv (Q : FrameMap) (A : Field) (p v : Point)
    (hQ : DifferentiableAt ℝ Q p) (hA : DifferentiableAt ℝ A p) :
    fderiv ℝ (rotatedField Q A) p v=productJet Q A p v := by
  have hline : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const v)
  have hq' : HasFDerivAt (𝕜 := ℝ) Q (fderiv ℝ Q p) (p+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using hQ.hasFDerivAt
  have ha' : HasFDerivAt A (fderiv ℝ A p) (p+(0:ℝ) • v) := by simpa using hA.hasFDerivAt
  have hr' : HasFDerivAt (rotatedField Q A) (fderiv ℝ (rotatedField Q A) p) (p+(0:ℝ) • v) := by
    simpa using (rotated_differentiable Q A p hQ hA).hasFDerivAt
  have hq := hq'.comp_hasDerivAt 0 hline
  have ha := ha'.comp_hasDerivAt 0 hline
  have hR := hr'.comp_hasDerivAt 0 hline
  have hactual : HasDerivAt (fun t : ℝ => rotatedField Q A (p+t • v))
      (productJet Q A p v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply HasDerivAt.sum
    intro a _
    simpa [add_comm] using (((hasDerivAt_pi.mp (hasDerivAt_pi.mp hq i) a).smul
      (hasDerivAt_pi.mp ha a)))
  exact hR.unique hactual

/-- The inverse Jacobian acts on the physical derivative direction. Merely
composing the scalar coefficients would give a different derivative. -/
theorem pushed_fderiv (F : Point → Point) (Q : FrameMap) (A : Field)
    (p v : Point) (hF : Function.Bijective F)
    (hi : DifferentiableAt ℝ (Function.invFun F) (F p))
    (hQ : DifferentiableAt ℝ Q p) (hA : DifferentiableAt ℝ A p) :
    fderiv ℝ (pushedField F Q A) (F p) v =
      productJet Q A p (fderiv ℝ (Function.invFun F) (F p) v) := by
  have hinv : Function.invFun F (F p)=p := Function.leftInverse_invFun hF.injective p
  have hrot := rotated_differentiable Q A p hQ hA
  have hrot' : DifferentiableAt ℝ (rotatedField Q A) (Function.invFun F (F p)) := by
    simpa only [hinv] using hrot
  change fderiv ℝ ((rotatedField Q A) ∘ Function.invFun F) (F p) v=_
  rw [fderiv_comp (F p) hrot' hi,ContinuousLinearMap.comp_apply,hinv]
  exact rotated_fderiv Q A p _ hQ hA

private theorem fderiv_coordinate (A : Field) (p : Point) (hA : DifferentiableAt ℝ A p)
    (axis : Fin 4) :
    fderiv ℝ A p (coordinateVector axis)=derivatives A p axis := by
  have hp : HasDerivAt (fun t : ℝ => Function.update p axis t) (coordinateVector axis) (p axis) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk : k=axis
    · subst k; simpa [coordinateVector] using hasDerivAt_id (p axis)
    · simpa [Function.update_of_ne hk,coordinateVector,Pi.single_eq_of_ne hk] using
        hasDerivAt_const (p axis) (p k)
  have hA' : HasFDerivAt A (fderiv ℝ A p) (Function.update p axis (p axis)) := by simpa using hA.hasFDerivAt
  have hh := hA'.comp_hasDerivAt (p axis) hp
  ext i k
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hh i) k).deriv).symm

theorem pushed_coordinate_jets (F : Point → Point) (Q : FrameMap) (A : Field)
    (p : Point) (hF : Function.Bijective F)
    (hi : DifferentiableAt ℝ (Function.invFun F) (F p))
    (hQ : DifferentiableAt ℝ Q p) (hA : DifferentiableAt ℝ A p) (axis : Fin 4) :
    derivatives (pushedField F Q A) (F p) axis =
      productJet Q A p (fderiv ℝ (Function.invFun F) (F p) (coordinateVector axis)) := by
  have hinv : Function.invFun F (F p)=p := Function.leftInverse_invFun hF.injective p
  have hd : DifferentiableAt ℝ (pushedField F Q A) (F p) :=
    ((show DifferentiableAt ℝ (rotatedField Q A) (Function.invFun F (F p)) by
      simpa only [hinv] using rotated_differentiable Q A p hQ hA).comp (F p) hi)
  rw [←fderiv_coordinate _ _ hd]
  exact pushed_fderiv F Q A p _ hF hi hQ hA

end KWFrameFieldJets
