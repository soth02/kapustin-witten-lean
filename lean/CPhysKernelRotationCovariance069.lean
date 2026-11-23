import CPhysFramePeriodChecks057
import A3SliceCore
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix

namespace CPhysKernelRotationCovariance069
open KWCPhys363

/-- Row-first real matrices acting on the original complex component space. -/
theorem literal_mv_composition (B C : Mat24) (q : C24) :
    mv (B * C) q = mv B (mv C q) := by
  funext i
  simp only [mv, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem literal_mv_scalar (B : Mat24) (c : ℂ) (q : C24) :
    mv B (fun k => c * q k) = fun k => c * mv B q k := by
  funext i
  simp only [mv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem negative_phase_transport (n : ℤ) (a phi : ℝ) :
    phase n phi * phase (-n) (a + phi) = phase (-n) a := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fourier_kernel_rotation_covariance
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (z : KWCPhys363.Cartesian) (a phi : ℝ) :
    let R : ℝ → KWCPhys363.Cartesian → KWCPhys363.Cartesian :=
      fun alpha z =>
        ![Real.cos alpha * z 0 - Real.sin alpha * z 1,
          Real.sin alpha * z 0 + Real.cos alpha * z 1, z 2]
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
    K (R phi z) a =
      KWCPhys363.mv (KWCPhys363.U phi)
        (fun k => KWCPhys363.phase n phi * K z (a + phi) k) := by
  let R : ℝ → Cartesian → Cartesian := fun alpha w =>
    ![Real.cos alpha * w 0 - Real.sin alpha * w 1,
      Real.sin alpha * w 0 + Real.cos alpha * w 1, w 2]
  have hR : R a (R phi z) = R (a + phi) z := by
    funext i
    fin_cases i <;> simp [R, Real.cos_add, Real.sin_add] <;> ring
  have hinv (alpha : ℝ) : Uinv alpha = U (-alpha) := by
    apply Matrix.inv_eq_left_inv
    rw [← CPhysFramePeriodicity057.U_add, neg_add_cancel,
      CPhysFramePeriodChecks057.U_zero]
  have hframe : U phi * Uinv (a + phi) = Uinv a := by
    rw [hinv, hinv, ← CPhysFramePeriodicity057.U_add]
    congr 1
    ring
  let q : C24 := fun i =>
    (sourceValue v ((Real.exp t) • R (a + phi) z) i : ℂ)
  change (fun k => phase (-n) a * mv (Uinv a)
    (fun i => (sourceValue v ((Real.exp t) • R a (R phi z)) i : ℂ)) k) =
    mv (U phi) (fun k => phase n phi *
      (phase (-n) (a + phi) * mv (Uinv (a + phi)) q k))
  rw [hR]
  change (fun k => phase (-n) a * mv (Uinv a) q k) =
    mv (U phi) (fun k => phase n phi *
      (phase (-n) (a + phi) * mv (Uinv (a + phi)) q k))
  simp only [← mul_assoc, negative_phase_transport]
  rw [literal_mv_scalar, ← literal_mv_composition, hframe]

end CPhysKernelRotationCovariance069
