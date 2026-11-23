import CPhysOriginalRadialCartesianDilation167
import CPhysCartesianFourierAverage066
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
open scoped ContDiff

namespace CPhysOriginalRadialCartesianWitness167

/-- Ordinary Cartesian calculus, independent of the Fourier representation. -/
theorem euler_witness_contDiff
    (F : KWCPhys363.Cartesian → KWCPhys363.C24)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (t : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : KWCPhys363.Cartesian =>
        Real.exp (t / 2) •
          ((1 / 2 : ℝ) • F (Real.exp t • z) +
            fderiv ℝ F (Real.exp t • z) (Real.exp t • z))) := by
  have hdil : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : KWCPhys363.Cartesian => Real.exp t • z) :=
    contDiff_const.smul contDiff_id
  have hD : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by simp)
  exact contDiff_const.smul
    ((contDiff_const.smul (hF.comp hdil)).add ((hD.comp hdil).clm_apply hdil))

/-- The exponential dilation curve has the explicit Euler derivative. -/
theorem dilation_curve_hasDerivAt
    (F : KWCPhys363.Cartesian → KWCPhys363.C24)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (t : ℝ)
    (z : KWCPhys363.Cartesian) :
    HasDerivAt (fun u : ℝ => Real.exp (u / 2) • F (Real.exp u • z))
      (Real.exp (t / 2) •
        ((1 / 2 : ℝ) • F (Real.exp t • z) +
          fderiv ℝ F (Real.exp t • z) (Real.exp t • z))) t := by
  have hdiff : HasFDerivAt F (fderiv ℝ F (Real.exp t • z)) (Real.exp t • z) :=
    ((hF.differentiable (by simp)) (Real.exp t • z)).hasFDerivAt
  have hcurve : HasDerivAt (fun u : ℝ => Real.exp u • z) (Real.exp t • z) t :=
    (Real.hasDerivAt_exp t).smul_const z
  have hcomp : HasDerivAt (fun u : ℝ => F (Real.exp u • z))
      (fderiv ℝ F (Real.exp t • z) (Real.exp t • z)) t :=
    hdiff.comp_hasDerivAt t hcurve
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (t / 2) * (1 / 2)) t :=
    ((hasDerivAt_id' t).div_const 2).exp
  have hprod := hexp.smul hcomp
  convert hprod using 1
  rw [smul_add, smul_smul, add_comm]

/-- Global inner-infinity smoothness of the exact original Euler witness. -/
theorem cartesian_radial_witness_smooth
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ) :
    let F0 : KWCPhys363.Cartesian → KWCPhys363.C24 :=
      CPhysOriginalFourierDomain069.average v n 0;
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : KWCPhys363.Cartesian =>
        Real.exp (t / 2) •
          ((1 / 2 : ℝ) • F0 (Real.exp t • z) +
            fderiv ℝ F0 (Real.exp t • z) (Real.exp t • z))) := by
  intro F0
  have hF0 : ContDiff ℝ (∞ : WithTop ℕ∞) F0 :=
    CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
  exact euler_witness_contDiff F0 hF0 t

/-- Every Cartesian point, with the same witness as the smoothness export. -/
theorem original_average_hasDerivAt_radial_witness
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (z : KWCPhys363.Cartesian) :
    let F0 : KWCPhys363.Cartesian → KWCPhys363.C24 :=
      CPhysOriginalFourierDomain069.average v n 0;
    HasDerivAt
      (fun u : ℝ => CPhysOriginalFourierDomain069.average v n u z)
      (Real.exp (t / 2) •
        ((1 / 2 : ℝ) • F0 (Real.exp t • z) +
          fderiv ℝ F0 (Real.exp t • z) (Real.exp t • z))) t := by
  intro F0
  have hF0 : ContDiff ℝ (∞ : WithTop ℕ∞) F0 :=
    CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
  have hfun : (fun u : ℝ => CPhysOriginalFourierDomain069.average v n u z) =
      (fun u : ℝ => Real.exp (u / 2) • F0 (Real.exp u • z)) := by
    funext u
    exact CPhysOriginalRadialCartesianDilation167.original_average_dilation v n u z
  rw [hfun]
  exact dilation_curve_hasDerivAt F0 hF0 t z

end CPhysOriginalRadialCartesianWitness167
