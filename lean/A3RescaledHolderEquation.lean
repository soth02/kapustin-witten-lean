import A3RescaledHolderJets
import A3ConstantPrincipalRows
import A3CutoffPhysical

noncomputable section
set_option maxHeartbeats 0
namespace KWA3RescaledHolderEquation
open KWTargetPerturbation KWStaticKWAlgebra KWStaticKWReconstruction
open KWAlignedAugmentedSource KWOperatorConjugation KWA1Operator KWQuadraticEnergy
open KWA3ConstantPrincipalRows KWA1BackgroundInteraction KWA2QuadraticAlgebra
open KWA2AlignedQuadratic KWA2ResidualDecomposition KWA3RescaledHolderJets
open KWA3HeightForcingLp

theorem physical_linear_split (B v : Correction) (p : Point) :
    physicalLinear B v p=physicalLinear 0 v p+physicalCoefficient B p (correctionValue v p) := by
  have hh := actual_background_difference B 0 v p
  simp only [sub_zero] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

theorem principal_solved (B v : Correction) (p : Point)
    (hB : DifferentiableAt ℝ (correctionValue B) p)
    (hv : DifferentiableAt ℝ (correctionValue v) p)
    (he : augmentedSource B v p=0) :
    physicalLinear 0 v p = -physicalForcing B p-
      physicalCoefficient B p (correctionValue v p)-
      bilinear (correctionValue v p) (correctionValue v p) := by
  have hh := physical_decomposition B v p hB.fst hB.snd hv.fst hv.snd
  rw [he,physical_linear_split] at hh
  change 0=physicalForcing B p+(physicalLinear 0 v p+
    physicalCoefficient B p (correctionValue v p))+quadratic (correctionValue v p) at hh
  rw [quadratic_eq_bilinear] at hh
  linear_combination -hh

/-- Literal first-order height-rescaled equation. The original forcing has
the negative h squared and the quadratic term has two rescaled values. -/
theorem rescaled_solved (B v : Correction) (p z : Point)
    (hB : DifferentiableAt ℝ (correctionValue B) (p+(p 3) • z))
    (hv : DifferentiableAt ℝ (correctionValue v) (p+(p 3) • z))
    (he : augmentedSource B v (p+(p 3) • z)=0) :
    physicalLinear 0 (rescaleCorrection p v) z =
      rescaledForcing p (physicalForcing B) z-
      ((p 3) • physicalCoefficient B (p+(p 3) • z))
        (correctionValue (rescaleCorrection p v) z)-
      bilinear (correctionValue (rescaleCorrection p v) z)
        (correctionValue (rescaleCorrection p v) z) := by
  rw [rescale_principal p z v hv,principal_solved B v _ hB hv he]
  simp only [rescaledForcing,rescale_value,smul_sub,smul_neg,map_smul,
    ContinuousLinearMap.smul_apply,smul_smul,neg_smul,pow_two]

theorem rescaled_principal_bound (B v : Correction) (p z : Point)
    (nu A M F : ℝ) (hp : 0 < p 3) (hp1 : p 3 ≤ 1) (hnu : 0 ≤ nu)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (_hF : 0 ≤ F)
    (hB : DifferentiableAt ℝ (correctionValue B) (p+(p 3) • z))
    (hv : DifferentiableAt ℝ (correctionValue v) (p+(p 3) • z))
    (he : augmentedSource B v (p+(p 3) • z)=0)
    (hval : ‖correctionValue (rescaleCorrection p v) z‖ ≤ A*(p 3)^nu)
    (hcoef : ‖(p 3) • physicalCoefficient B (p+(p 3) • z)‖ ≤ M)
    (hforce : ‖rescaledForcing p (physicalForcing B) z‖ ≤ F*(p 3)^nu) :
    ‖physicalLinear 0 (rescaleCorrection p v) z‖ ≤
      (F+M*A+‖bilinear‖*A^2)*(p 3)^nu := by
  have hx : 0 ≤ (p 3)^nu := Real.rpow_nonneg hp.le _
  have hx1 : (p 3)^nu ≤ 1 := Real.rpow_le_one hp.le hp1 hnu
  have hlin := (((p 3) • physicalCoefficient B (p+(p 3) • z)).le_opNorm
    (correctionValue (rescaleCorrection p v) z)).trans
      (mul_le_mul hcoef hval (norm_nonneg _) hM)
  have hquad := (bilinear_bound (correctionValue (rescaleCorrection p v) z)
    (correctionValue (rescaleCorrection p v) z)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hval (norm_nonneg bilinear)) hval
        (norm_nonneg _) (mul_nonneg (norm_nonneg bilinear) (mul_nonneg hA hx)))
  have hxx : (p 3)^nu*(p 3)^nu ≤ (p 3)^nu := by nlinarith
  have hq : ‖bilinear (correctionValue (rescaleCorrection p v) z)
      (correctionValue (rescaleCorrection p v) z)‖ ≤ ‖bilinear‖*A^2*(p 3)^nu := by
    apply hquad.trans
    calc
      _ = (‖bilinear‖*A^2)*((p 3)^nu*(p 3)^nu) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxx (by positivity)
  rw [rescaled_solved B v p z hB hv he]
  calc
    _ ≤ ‖rescaledForcing p (physicalForcing B) z-
        ((p 3) • physicalCoefficient B (p+(p 3) • z))
          (correctionValue (rescaleCorrection p v) z)‖+
        ‖bilinear (correctionValue (rescaleCorrection p v) z)
          (correctionValue (rescaleCorrection p v) z)‖ := norm_sub_le _ _
    _ ≤ (‖rescaledForcing p (physicalForcing B) z‖+
        ‖((p 3) • physicalCoefficient B (p+(p 3) • z))
          (correctionValue (rescaleCorrection p v) z)‖)+
        ‖bilinear (correctionValue (rescaleCorrection p v) z)
          (correctionValue (rescaleCorrection p v) z)‖ :=
      add_le_add_right (norm_sub_le _ _) _
    _ ≤ (F*(p 3)^nu+M*(A*(p 3)^nu))+‖bilinear‖*A^2*(p 3)^nu :=
      add_le_add (add_le_add hforce hlin) hq
    _ = _ := by ring

end KWA3RescaledHolderEquation
