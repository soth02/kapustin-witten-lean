import CPhysCartesianFourierIntegrand065
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix
universe u
namespace CPhysFourierBaseProfile075

theorem continuous_fixed_cartesian_slice
    {E : Type u} [TopologicalSpace E]
    (K : KWCPhys363.Cartesian → ℝ → E)
    (hK : Continuous
      (fun za : KWCPhys363.Cartesian × ℝ => K za.1 za.2))
    (z : KWCPhys363.Cartesian) :
    Continuous (K z) := by
  have hp : Continuous (fun a : ℝ => ((z, a) : KWCPhys363.Cartesian × ℝ)) :=
    (continuous_const : Continuous (fun _ : ℝ => z)).prodMk
      (continuous_id : Continuous (fun a : ℝ => a))
  have hc := hK.comp hp
  dsimp only [Function.comp_def] at hc
  exact hc

theorem fourier_kernel_intervalIntegrable
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
      fun z α k =>
        KWCPhys363.phase (-n) α *
          KWCPhys363.mv (KWCPhys363.Uinv α)
            (fun i : Fin 24 =>
              (KWCPhys363.sourceValue v
                ((Real.exp t) •
                  ![Real.cos α * z 0 - Real.sin α * z 1,
                    Real.sin α * z 0 + Real.cos α * z 1,
                    z 2]) i : ℂ)) k
    IntervalIntegrable (K (KWCPhys363.spherePoint h 0)) volume 0 (2 * Real.pi) := by
  let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
    fun z α k => KWCPhys363.phase (-n) α *
      KWCPhys363.mv (KWCPhys363.Uinv α)
        (fun i : Fin 24 => (KWCPhys363.sourceValue v
          ((Real.exp t) • ![Real.cos α * z 0 - Real.sin α * z 1,
            Real.sin α * z 0 + Real.cos α * z 1, z 2]) i : ℂ)) k
  have hj :=
    (CPhysCartesianFourierIntegrand065.fourier_integrand_contDiff v hv n t).continuous
  have hc := continuous_fixed_cartesian_slice K hj (KWCPhys363.spherePoint h 0)
  exact hc.intervalIntegrable _ _

/-- No square-root derivative or pole trace enters this identity. -/
theorem rotate_sphere_at_zero (h : KWCPhys363.Height) (a : ℝ) :
    (![Real.cos a * KWCPhys363.spherePoint h 0 0 -
         Real.sin a * KWCPhys363.spherePoint h 0 1,
       Real.sin a * KWCPhys363.spherePoint h 0 0 +
         Real.cos a * KWCPhys363.spherePoint h 0 1,
       KWCPhys363.spherePoint h 0 2] : KWCPhys363.Cartesian) =
      KWCPhys363.spherePoint h a := by
  ext i
  fin_cases i <;> simp [KWCPhys363.spherePoint, mul_comm]

/-- Real continuous-linear evaluation commutes with the genuine vector integral. -/
theorem coordinate_interval_integral
    (f : ℝ → KWCPhys363.C24)
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) (k : Fin 24) :
    (∫ a in (0 : ℝ)..(2 * Real.pi), f a k) =
      (∫ a in (0 : ℝ)..(2 * Real.pi), f a) k := by
  exact (ContinuousLinearMap.proj k : KWCPhys363.C24 →L[ℝ] ℂ).intervalIntegral_comp_comm hf

theorem fourier_average_at_zero_azimuth
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) :
    let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
      fun z α k =>
        KWCPhys363.phase (-n) α *
          KWCPhys363.mv (KWCPhys363.Uinv α)
            (fun i : Fin 24 =>
              (KWCPhys363.sourceValue v
                ((Real.exp t) •
                  ![Real.cos α * z 0 - Real.sin α * z 1,
                    Real.sin α * z 0 + Real.cos α * z 1,
                    z 2]) i : ℂ)) k
    (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        K (KWCPhys363.spherePoint h 0) α)) =
      KWCPhys363.prof v n t h := by
  let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
    fun z α k => KWCPhys363.phase (-n) α *
      KWCPhys363.mv (KWCPhys363.Uinv α)
        (fun i : Fin 24 => (KWCPhys363.sourceValue v
          ((Real.exp t) • ![Real.cos α * z 0 - Real.sin α * z 1,
            Real.sin α * z 0 + Real.cos α * z 1, z 2]) i : ℂ)) k
  have hi : IntervalIntegrable (K (KWCPhys363.spherePoint h 0))
      volume 0 (2 * Real.pi) := fourier_kernel_intervalIntegrable v hv n t h
  change (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
    (∫ a in (0 : ℝ)..(2 * Real.pi), K (KWCPhys363.spherePoint h 0) a)) = _
  ext k
  change ((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) *
    (∫ a in (0 : ℝ)..(2 * Real.pi), K (KWCPhys363.spherePoint h 0) a) k =
    ((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) *
      ∫ a in (0 : ℝ)..(2 * Real.pi),
        KWCPhys363.phase (-n) a * KWCPhys363.mv (KWCPhys363.Uinv a)
          (fun i => (KWCPhys363.sourceValue v
            (KWCPhys363.spatialPoint (Real.exp t) h a) i : ℂ)) k
  rw [← coordinate_interval_integral _ hi k]
  congr 1
  apply intervalIntegral.integral_congr
  intro a ha
  dsimp only [K, KWCPhys363.spatialPoint]
  rw [rotate_sphere_at_zero]

end CPhysFourierBaseProfile075
