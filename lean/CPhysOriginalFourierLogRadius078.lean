import CPhysCartesianFourierAverage066
import CPhysFourierBaseProfile075
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
open scoped ContDiff Matrix
namespace CPhysOriginalFourierLogRadius078

/-- The literal planar rotation commutes with real scalar dilation. -/
theorem rotate_smul (c α : ℝ) (z : KWCPhys363.Cartesian) :
    (![Real.cos α * (c • z) 0 - Real.sin α * (c • z) 1,
      Real.sin α * (c • z) 0 + Real.cos α * (c • z) 1,
      (c • z) 2] : KWCPhys363.Cartesian) =
      c • ![Real.cos α * z 0 - Real.sin α * z 1,
        Real.sin α * z 0 + Real.cos α * z 1, z 2] := by
  ext i
  fin_cases i <;> simp [smul_eq_mul] <;> ring

/-- The original profile at log-radius `t` is `exp(t/2)` times the SAME
`t = 0` normalized average (the accepted 066 object) at the dilated point
`exp t • spherePoint h 0`. -/
theorem profile_dilation_identity
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    KWCPhys363.prof v n t h =
      ((Real.exp (t / 2) : ℝ) : ℂ) •
        ((((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
          (∫ α in (0 : ℝ)..(2 * Real.pi),
            (fun (z : KWCPhys363.Cartesian) (α : ℝ) (k : Fin 24) =>
              KWCPhys363.phase (-n) α *
                KWCPhys363.mv (KWCPhys363.Uinv α)
                  (fun i : Fin 24 =>
                    (KWCPhys363.sourceValue v
                      ((Real.exp 0) •
                        ![Real.cos α * z 0 - Real.sin α * z 1,
                          Real.sin α * z 0 + Real.cos α * z 1,
                          z 2]) i : ℂ)) k)
              (Real.exp t • KWCPhys363.spherePoint h 0) α))) := by
  have e : (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        (fun (z : KWCPhys363.Cartesian) (α : ℝ) (k : Fin 24) =>
          KWCPhys363.phase (-n) α *
            KWCPhys363.mv (KWCPhys363.Uinv α)
              (fun i : Fin 24 =>
                (KWCPhys363.sourceValue v
                  ((Real.exp t) •
                    ![Real.cos α * z 0 - Real.sin α * z 1,
                      Real.sin α * z 0 + Real.cos α * z 1,
                      z 2]) i : ℂ)) k)
          (KWCPhys363.spherePoint h 0) α)) =
      KWCPhys363.prof v n t h :=
    CPhysFourierBaseProfile075.fourier_average_at_zero_azimuth v hv n t h
  rw [← e, smul_smul, ← Complex.ofReal_mul, zero_div, Real.exp_zero, one_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro α _
  funext k
  simp only [Real.exp_zero, one_smul]
  rw [rotate_smul]

/-- RSM: every original Fourier profile coordinate curve is smooth in log-radius. -/
theorem original_profile_log_radius_contDiff
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (h : KWCPhys363.Height) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun t : ℝ => KWCPhys363.prof v n t h) := by
  have hF0 := CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
  dsimp only at hF0
  have hcurve : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun t : ℝ => Real.exp t • KWCPhys363.spherePoint h 0) :=
    Real.contDiff_exp.smul contDiff_const
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => Real.exp (t / 2)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const 2)
  have hmain := hc.smul (hF0.comp hcurve)
  convert hmain using 1
  funext t
  refine (profile_dilation_identity v hv n t h).trans ?_
  exact Complex.coe_smul _ _

end CPhysOriginalFourierLogRadius078
