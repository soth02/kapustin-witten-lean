import CPhysKernelRotationCovariance069
import CPhysFourierPeriodicShift075
import CPhysFourierBaseProfile075
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix

namespace CPhysFourierAllAngleReconstruction069
open KWCPhys363

/-- A finite row-first complex action is real continuous-linear; the hypothesis
is genuine interval integrability, rather than a totalized integral identity. -/
theorem literal_action_interval_integral
    (B : Mat24) (c : ℂ) (f : ℝ → C24)
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    (∫ a in (0 : ℝ)..(2 * Real.pi), mv B (fun k => c * f a k)) =
      mv B (fun k => c * (∫ a in (0 : ℝ)..(2 * Real.pi), f a) k) := by
  let L : C24 →L[ℝ] C24 := ContinuousLinearMap.pi
    (fun i => ∑ k : Fin 24, ((B i k : ℂ) * c) •
      (ContinuousLinearMap.proj k : C24 →L[ℝ] ℂ))
  have hL (q : C24) : L q = mv B (fun k => c * q k) := by
    funext i
    simp [L, mv, mul_assoc]
  simpa only [hL] using L.intervalIntegral_comp_comm hf

/-- The SAME normalized vector average reconstructs the ORIGINAL profile at
every real azimuth and every legal Height, including the pole h = 1. -/
theorem fourier_average_reconstruction
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : KWCPhys363.Height) (phi : ℝ) :
    let K : KWCPhys363.Cartesian → ℝ → KWCPhys363.C24 :=
      fun z alpha k =>
        KWCPhys363.phase (-n) alpha *
          KWCPhys363.mv (KWCPhys363.Uinv alpha)
            (fun i : Fin 24 =>
              (KWCPhys363.sourceValue v
                ((Real.exp t) •
                  ![Real.cos alpha * z 0 - Real.sin alpha * z 1,
                    Real.sin alpha * z 0 + Real.cos alpha * z 1,
                    z 2]) i : ℂ)) k
    (((Real.exp (t / 2) * KWCPhys363.fourierNormalization : ℝ) : ℂ) •
      (∫ alpha in (0 : ℝ)..(2 * Real.pi),
        K (KWCPhys363.spherePoint h phi) alpha)) =
      KWCPhys363.reconstruction n (KWCPhys363.prof v n t) h phi := by
  intro K
  let z := spherePoint h 0
  let c : ℂ := ((Real.exp (t / 2) * fourierNormalization : ℝ) : ℂ)
  have hcov (a : ℝ) : K (spherePoint h phi) a =
      mv (U phi) (fun k => phase n phi * K z (a + phi) k) := by
    have hc := CPhysKernelRotationCovariance069.fourier_kernel_rotation_covariance
      v hv n t (spherePoint h 0) a phi
    change K (![Real.cos phi * spherePoint h 0 0 - Real.sin phi * spherePoint h 0 1,
      Real.sin phi * spherePoint h 0 0 + Real.cos phi * spherePoint h 0 1,
      spherePoint h 0 2]) a =
      mv (U phi) (fun k => phase n phi * K z (a + phi) k) at hc
    rw [CPhysFourierBaseProfile075.rotate_sphere_at_zero] at hc
    exact hc
  have hi : IntervalIntegrable (fun a => K z (a + phi)) volume 0 (2 * Real.pi) :=
    CPhysFourierPeriodicShift075.shifted_kernel_intervalIntegrable
      v hv n t z phi 0 (2 * Real.pi)
  have hshift : (∫ a in (0 : ℝ)..(2 * Real.pi), K z (a + phi)) =
      (∫ a in (0 : ℝ)..(2 * Real.pi), K z a) :=
    (CPhysFourierPeriodicShift075.fourier_kernel_integral_shift v hv n t z phi).2
  have hbase : c • (∫ a in (0 : ℝ)..(2 * Real.pi), K z a) = prof v n t h :=
    CPhysFourierBaseProfile075.fourier_average_at_zero_azimuth v hv n t h
  change c • (∫ a in (0 : ℝ)..(2 * Real.pi), K (spherePoint h phi) a) = _
  simp_rw [hcov]
  rw [literal_action_interval_integral (U phi) (phase n phi) _ hi, hshift]
  unfold reconstruction
  rw [← hbase]
  change (fun k => c * mv (U phi)
      (fun j => phase n phi * (∫ a in (0 : ℝ)..(2 * Real.pi), K z a) j) k) =
    mv (U phi) (fun k => phase n phi *
      (c * (∫ a in (0 : ℝ)..(2 * Real.pi), K z a) k))
  have hmul : (fun k => phase n phi *
      (c * (∫ a in (0 : ℝ)..(2 * Real.pi), K z a) k)) =
      (fun k => c * (phase n phi * (∫ a in (0 : ℝ)..(2 * Real.pi), K z a) k)) := by
    funext k
    ring
  rw [hmul]
  exact (CPhysKernelRotationCovariance069.literal_mv_scalar (U phi) c
    (fun k => phase n phi * (∫ a in (0 : ℝ)..(2 * Real.pi), K z a) k)).symm

end CPhysFourierAllAngleReconstruction069
