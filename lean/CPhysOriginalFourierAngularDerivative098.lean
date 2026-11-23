import CPhysReconstructionAzimuthDerivative098
import CPhysCartesianFourierAverage066
import CPhysFourierAllAngleReconstruction069
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Matrix

namespace CPhysOriginalFourierAngularDerivative098

theorem spherePoint_hasDerivAt_zero (h : KWCPhys363.Height) :
    HasDerivAt (KWCPhys363.spherePoint h)
      ![0, KWCPhys363.s (h : ℝ), 0] 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [KWCPhys363.spherePoint] using
      (Real.hasDerivAt_cos (0 : ℝ)).const_mul (Real.sqrt (1 - (h : ℝ)^2))
  · simpa [KWCPhys363.spherePoint, KWCPhys363.s, KWCPhys363.p] using
      (Real.hasDerivAt_sin (0 : ℝ)).const_mul (Real.sqrt (1 - (h : ℝ)^2))
  · simpa [KWCPhys363.spherePoint] using
      (hasDerivAt_const (0 : ℝ) (h : ℝ))

theorem original_angular_eq_cartesian
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    let F : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z =>
      (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ alpha in (0 : ℝ)..(2 * Real.pi),
          (fun k : Fin 24 =>
            KWCPhys363.phase (-n) alpha *
              KWCPhys363.mv (KWCPhys363.Uinv alpha)
                (fun i : Fin 24 =>
                  (KWCPhys363.sourceValue v
                    ((Real.exp t) •
                      ![Real.cos alpha * z 0 - Real.sin alpha * z 1,
                        Real.sin alpha * z 0 + Real.cos alpha * z 1,
                        z 2]) i : ℂ)) k)))
    KWCPhys363.angular n (KWCPhys363.prof v n t) (h : ℝ) =
      fderiv ℝ F (KWCPhys363.spherePoint h 0)
        ![0, KWCPhys363.s (h : ℝ), 0] := by
  intro F
  have hsm : ContDiff ℝ (∞ : WithTop ℕ∞) F :=
    CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n t
  have hd : HasFDerivAt F (fderiv ℝ F (KWCPhys363.spherePoint h 0))
      (KWCPhys363.spherePoint h 0) :=
    ((hsm.differentiable (by simp)) (KWCPhys363.spherePoint h 0)).hasFDerivAt
  have hc : HasDerivAt (fun phi => F (KWCPhys363.spherePoint h phi))
      (fderiv ℝ F (KWCPhys363.spherePoint h 0)
        ![0, KWCPhys363.s (h : ℝ), 0]) 0 :=
    hd.comp_hasDerivAt (0 : ℝ) (spherePoint_hasDerivAt_zero h)
  have heq : (fun phi => F (KWCPhys363.spherePoint h phi)) =
      KWCPhys363.reconstruction n (KWCPhys363.prof v n t) h := by
    funext phi
    exact CPhysFourierAllAngleReconstruction069.fourier_average_reconstruction
      v hv n t h phi
  rw [heq] at hc
  exact (CPhysReconstructionAzimuthDerivative098.reconstruction_hasDerivAt_zero
    n (KWCPhys363.prof v n t) h).unique hc

end CPhysOriginalFourierAngularDerivative098
