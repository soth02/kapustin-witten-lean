import CPhysOriginalFourierRadialEuler093
import CPhysCartesianFourierInterchange065
import CPhysSourceValueSmooth114
import CPhysFourierKernelDirectional139
import CPhysSmoothKernelIntegralEvaluation139

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace CPhysOriginalShiftedRadialFourier139

/-- The rotated Euler point is the literal spatial point at angle `φ`. -/
theorem rotate_spherePoint (t : ℝ) (h : KWCPhys363.Height) (φ : ℝ) :
    (![Real.cos φ * (Real.exp t • KWCPhys363.spherePoint h 0) 0 -
        Real.sin φ * (Real.exp t • KWCPhys363.spherePoint h 0) 1,
      Real.sin φ * (Real.exp t • KWCPhys363.spherePoint h 0) 0 +
        Real.cos φ * (Real.exp t • KWCPhys363.spherePoint h 0) 1,
      (Real.exp t • KWCPhys363.spherePoint h 0) 2] : KWCPhys363.Cartesian) =
      KWCPhys363.spatialPoint (Real.exp t) h φ := by
  ext i
  fin_cases i <;>
    simp [KWCPhys363.spatialPoint, KWCPhys363.spherePoint] <;> ring

/-- A real scalar inside the real-to-complex inclusion factors out of `mv`. -/
theorem mv_ofReal_mul (B : KWCPhys363.Mat24) (e : ℝ) (d : Fin 24 → ℝ) (k : Fin 24) :
    KWCPhys363.mv B (fun i : Fin 24 => ((e * d i : ℝ) : ℂ)) k =
      (e : ℂ) * KWCPhys363.mv B (fun i : Fin 24 => (d i : ℂ)) k := by
  simp only [KWCPhys363.mv, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The same factorization with the cast already split. -/
theorem mv_ofReal_mul' (B : KWCPhys363.Mat24) (e : ℝ) (d : Fin 24 → ℝ) (k : Fin 24) :
    KWCPhys363.mv B (fun i : Fin 24 => (e : ℂ) * (d i : ℂ)) k =
      (e : ℂ) * KWCPhys363.mv B (fun i : Fin 24 => (d i : ℂ)) k := by
  simpa only [Complex.ofReal_mul] using mv_ofReal_mul B e d k

theorem original_shifted_radial_fourier
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (n : ℤ) (t : ℝ) (h : KWCPhys363.Height) :
    KWCPhys363.radialDeriv v n t (h : ℝ) -
        (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ) =
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWCPhys363.phase (-n) φ *
            KWCPhys363.mv (KWCPhys363.Uinv φ)
              (fun i : Fin 24 =>
                (Real.exp (t / 2) *
                  (fderiv ℝ (fun z : KWCPhys363.Cartesian => KWCPhys363.sourceValue v z i)
                    (KWCPhys363.spatialPoint (Real.exp t) h φ)
                    (KWCPhys363.spatialPoint (Real.exp t) h φ)) : ℂ)) k)) := by
  -- Step 1: the accepted radial Euler identity and the half-term cancellation.
  have hrde := CPhysOriginalFourierRadialEuler093.original_radialDeriv_eq_euler v hv n t h
  simp only at hrde
  have hext : KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ) =
      KWCPhys363.prof v n t h := by
    simp only [KWCPhys363.extend, dif_pos h.property, Subtype.coe_eta]
  rw [hrde, hext]
  -- Step 2: the unnormalized kernel at scale `exp 0`, smooth by the accepted child.
  set x : KWCPhys363.Cartesian := Real.exp t • KWCPhys363.spherePoint h 0 with hx
  let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 := fun z α =>
    fun k : Fin 24 =>
      KWCPhys363.phase (-n) α *
        KWCPhys363.mv (KWCPhys363.Uinv α)
          (fun i : Fin 24 =>
            (KWCPhys363.sourceValue v
              ((Real.exp 0) •
                ![Real.cos α * z 0 - Real.sin α * z 1,
                  Real.sin α * z 0 + Real.cos α * z 1,
                  z 2]) i : ℂ)) k
  have hK : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry K) :=
    CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff v hv n 0
  have hG := CPhysCartesianFourierInterchange065.smooth_kernel_integral_hasFDerivAt K hK x
  set c : ℂ := ((Real.exp (0 / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) with hc
  have hF0 : fderiv ℝ (fun z : KWCPhys363.Cartesian =>
        c • ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) x =
      c • fderiv ℝ (fun z : KWCPhys363.Cartesian =>
        ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) x :=
    fderiv_const_smul hG.differentiableAt c
  -- Step 3: coordinatewise evaluation through DCI and PCD.
  have hdir (α : ℝ) (k : Fin 24) :
      (fderiv ℝ (fun z : KWCPhys363.Cartesian => K z α) x x) k =
        KWCPhys363.phase (-n) α *
          KWCPhys363.mv (KWCPhys363.Uinv α)
            (fun i : Fin 24 =>
              ((fderiv ℝ (fun z : KWCPhys363.Cartesian =>
                  KWCPhys363.sourceValue v z i)
                (KWCPhys363.spatialPoint (Real.exp t) h α)
                (KWCPhys363.spatialPoint (Real.exp t) h α) : ℝ) : ℂ)) k := by
    have hKα : (fun z : KWCPhys363.Cartesian => K z α) =
        (fun z j => KWCPhys363.phase (-n) α *
          KWCPhys363.mv (KWCPhys363.Uinv α)
            (fun i : Fin 24 => (KWCPhys363.sourceValue v
              (![Real.cos α * z 0 - Real.sin α * z 1,
                Real.sin α * z 0 + Real.cos α * z 1, z 2] : KWCPhys363.Cartesian)
                i : ℂ)) j) := by
      funext z j
      simp only [K, Real.exp_zero, one_smul]
    rw [hKα, CPhysFourierKernelDirectional139.kernel_directional_coordinate v hv n α x x k]
    simp only [hx, rotate_spherePoint]
  funext k
  have hsub : ((1 / 2 : ℝ) • KWCPhys363.prof v n t h +
        Real.exp (t / 2) • (fderiv ℝ (fun z : KWCPhys363.Cartesian =>
          c • ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) x x) -
        (1 / 2 : ℂ) • KWCPhys363.prof v n t h) k =
      (Real.exp (t / 2) : ℂ) * (c * (fderiv ℝ (fun z : KWCPhys363.Cartesian =>
          ∫ α in (0 : ℝ)..(2 * Real.pi), K z α) x x) k) := by
    rw [hF0]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smul_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  refine hsub.trans ?_
  rw [CPhysSmoothKernelIntegralEvaluation139.smooth_kernel_fderiv_apply_coordinate K hK x x k]
  simp only [hdir, hc, Real.exp_zero, zero_div, one_mul]
  simp only [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [mv_ofReal_mul']
  ring
end CPhysOriginalShiftedRadialFourier139
