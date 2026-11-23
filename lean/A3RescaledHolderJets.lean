import A3LinearHolder
import A3HeightSourceRescale
import A2ResidualDecomposition
import A3ConstantPrincipalRows

noncomputable section
set_option maxHeartbeats 0
namespace KWA3RescaledHolderJets
open KWTargetPerturbation KWStaticKWAlgebra
open KWStaticKWReconstruction (derivatives)
open KWAlignedAugmentedSource KWOperatorConjugation KWA1Operator
open KWA1PullbackJets KWA3LinearHolder KWA3HeightForcingLp KWA3HeightSourceRescale Set
open KWA1LocalRows KWA3ConstantPrincipalRows KWA1BackgroundInteraction
open scoped ContDiff

def rescaleField (p : Point) (h : ℝ) (v : Field) : Field := fun z => h • v (p+h • z)
def rescaleCorrection (p : Point) (v : Correction) : Correction :=
  (rescaleField p (p 3) v.1,rescaleField p (p 3) v.2)

theorem rescale_value (p : Point) (v : Correction) (z : Point) :
    correctionValue (rescaleCorrection p v) z=(p 3) • correctionValue v (p+(p 3) • z) := rfl

theorem affine_smooth (p : Point) (h : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Point => p+h • z) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

theorem rescale_smooth (p : Point) (hp : p ∈ halfSpace) (v : Correction)
    (hv : SmoothCorrection v) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue (rescaleCorrection p v)) normalizedBall := by
  have hm : MapsTo (fun z : Point => p+(p 3) • z) normalizedBall halfSpace :=
    fun z hz => (rescaled_height_bounds p z hp hz).1
  change ContDiffOn ℝ (∞ : WithTop ℕ∞)
    (fun z => (p 3) • correctionValue v (p+(p 3) • z)) normalizedBall
  exact contDiffOn_const.smul (hv.comp (affine_smooth p (p 3)).contDiffOn hm)

theorem rescale_derivatives (p z : Point) (h : ℝ) (v : Field)
    (hv : DifferentiableAt ℝ v (p+h • z)) :
    derivatives (rescaleField p h v) z=h^2 • derivatives v (p+h • z) := by
  have hm : HasFDerivAt (fun z : Point => p+h • z)
      (h • ContinuousLinearMap.id ℝ Point) z :=
    ((hasFDerivAt_id z).const_smul h).const_add p
  have hf := (hv.hasFDerivAt.comp z hm).const_smul h
  dsimp only [Function.comp_def] at hf
  funext axis
  rw [←fderiv_coordinate (rescaleField p h v) z hf.differentiableAt]
  change fderiv ℝ (fun z => h • v (p+h • z)) z (coordinateVector axis)=_
  rw [hf.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_smul]
  rw [fderiv_coordinate v (p+h • z) hv]
  simp only [pow_two,Pi.smul_apply]

theorem rescale_principal (p z : Point) (v : Correction)
    (hv : DifferentiableAt ℝ (correctionValue v) (p+(p 3) • z)) :
    physicalLinear 0 (rescaleCorrection p v) z=(p 3)^2 • physicalLinear 0 v (p+(p 3) • z) := by
  have ha := rescale_derivatives p z (p 3) v.1 hv.fst
  have hb := rescale_derivatives p z (p 3) v.2 hv.snd
  have hz (w : Correction) (x : Point) : physicalLinear 0 w x=
      principal (derivatives w.1 x,derivatives w.2 x) := by
    change rowsMap 0 (correctionValue w x,(derivatives w.1 x,derivatives w.2 x))=_
    rw [rows_constant_principal]
    simp
  rw [hz,hz]
  change principal (derivatives (rescaleField p (p 3) v.1) z,
    derivatives (rescaleField p (p 3) v.2) z)=_
  rw [ha,hb]
  have hs := (rowsMap (0 : Fields×Fields)).map_smul ((p 3)^2)
    ((0 : Fields×Fields),(derivatives v.1 (p+(p 3) • z),derivatives v.2 (p+(p 3) • z)))
  simpa [rows_constant_principal] using hs

end KWA3RescaledHolderJets
