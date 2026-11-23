import CPhysOriginalFourierLogRadius078
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix
namespace CPhysOriginalFourierRadialEuler093

/-- RDE (1): exact radial Euler derivative of the original Fourier profile at
fixed height `h` (including `h = 1`), through the SAME `t = 0` normalized
average `F0` of the accepted ASM theorem and the accepted RSM dilation identity. -/
theorem original_profile_hasDerivAt_radial_euler
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    let F0 : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z =>
      (((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          (fun k : Fin 24 =>
            KWCPhys363.phase (-n) α *
              KWCPhys363.mv (KWCPhys363.Uinv α)
                (fun i : Fin 24 =>
                  (KWCPhys363.sourceValue v
                    ((Real.exp 0) •
                      ![Real.cos α * z 0 - Real.sin α * z 1,
                        Real.sin α * z 0 + Real.cos α * z 1,
                        z 2]) i : ℂ)) k)))
    let x : KWCPhys363.Cartesian := Real.exp t • KWCPhys363.spherePoint h 0
    HasDerivAt (fun u : ℝ => KWCPhys363.prof v n u h)
      ((1 / 2 : ℝ) • KWCPhys363.prof v n t h +
        Real.exp (t / 2) • (fderiv ℝ F0 x x)) t := by
  intro F0 x
  have hF0 : ContDiff ℝ (∞ : WithTop ℕ∞) F0 := by
    have h0 := CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
    dsimp only at h0
    exact h0
  have hdiff : HasFDerivAt F0 (fderiv ℝ F0 x) x :=
    ((hF0.differentiable (by simp)) x).hasFDerivAt
  have hcurve : HasDerivAt (fun u : ℝ => Real.exp u • KWCPhys363.spherePoint h 0)
      (Real.exp t • KWCPhys363.spherePoint h 0) t :=
    (Real.hasDerivAt_exp t).smul_const (KWCPhys363.spherePoint h 0)
  have hcomp : HasDerivAt
      (fun u : ℝ => F0 (Real.exp u • KWCPhys363.spherePoint h 0))
      (fderiv ℝ F0 x x) t := by
    have hl : HasFDerivAt F0 (fderiv ℝ F0 x)
        (Real.exp t • KWCPhys363.spherePoint h 0) := hdiff
    exact hl.comp_hasDerivAt t hcurve
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (t / 2) * (1 / 2)) t :=
    ((hasDerivAt_id' t).div_const 2).exp
  have hprod := hexp.smul hcomp
  have hfun : (fun u : ℝ => KWCPhys363.prof v n u h) =
      fun u : ℝ => Real.exp (u / 2) • F0 (Real.exp u • KWCPhys363.spherePoint h 0) := by
    funext u
    exact (CPhysOriginalFourierLogRadius078.profile_dilation_identity v hv n u h).trans
      (Complex.coe_smul _ _)
  have hval : KWCPhys363.prof v n t h = Real.exp (t / 2) • F0 x := congrFun hfun t
  rw [hval, hfun]
  convert hprod using 1
  rw [add_comm, smul_smul, mul_comm]

/-- RDE (2): the literal coordinate `radialDeriv` of the original carrier equals
the same Euler vector, at every height in `(0,1]` (pole `h = 1` included). -/
theorem original_radialDeriv_eq_euler
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    let F0 : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z =>
      (((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          (fun k : Fin 24 =>
            KWCPhys363.phase (-n) α *
              KWCPhys363.mv (KWCPhys363.Uinv α)
                (fun i : Fin 24 =>
                  (KWCPhys363.sourceValue v
                    ((Real.exp 0) •
                      ![Real.cos α * z 0 - Real.sin α * z 1,
                        Real.sin α * z 0 + Real.cos α * z 1,
                        z 2]) i : ℂ)) k)))
    let x : KWCPhys363.Cartesian := Real.exp t • KWCPhys363.spherePoint h 0
    KWCPhys363.radialDeriv v n t (h : ℝ) =
      (1 / 2 : ℝ) • KWCPhys363.prof v n t h +
        Real.exp (t / 2) • (fderiv ℝ F0 x x) := by
  intro F0 x
  have hd : HasDerivAt (fun u : ℝ => KWCPhys363.prof v n u h)
      ((1 / 2 : ℝ) • KWCPhys363.prof v n t h +
        Real.exp (t / 2) • (fderiv ℝ F0 x x)) t :=
    original_profile_hasDerivAt_radial_euler v hv n t h
  have hext : ∀ k : Fin 24,
      (fun u : ℝ => KWCPhys363.extend (KWCPhys363.prof v n u) (h : ℝ) k) =
        fun u : ℝ => KWCPhys363.prof v n u h k := by
    intro k
    funext u
    simp only [KWCPhys363.extend, dif_pos h.property, Subtype.coe_eta]
  funext k
  simp only [KWCPhys363.radialDeriv]
  rw [hext k]
  exact ((hasDerivAt_pi.1 hd) k).deriv

end CPhysOriginalFourierRadialEuler093
