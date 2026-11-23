import CPhysOriginalH2FourierCoefficient224
import CPhysOriginalH2SphericalChart224
import CPhysSignedOutputFrameSquare225
import CPhysPeriodicFrameParseval135
import CPhysOriginalOutputAngularParseval225Regularity
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped BigOperators ENNReal Matrix
namespace CPhysOriginalOutputAngularParseval225
open CPhysOriginalH2FourierCoefficient224

theorem square_real_smul (c : ℝ) (w : C24) :
    square ((c : ℂ) • w) = c ^ 2 * square w := by
  simp only [square, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem exp_amplitude_square (t : ℝ) :
    Real.exp (3 * t / 2) ^ 2 = Real.exp (3 * t) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem original_output_angular_parseval
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : Height) (hh : (h : ℝ) < 1) :
    (∫⁻ phi : ℝ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (Real.exp (3 * t)) *
        ENNReal.ofReal (‖KWEnergyStepC3H2Model315.H2 v
          (spatialPoint (Real.exp t) h phi)‖ ^ 2)) =
      ∑' n : ℤ, ENNReal.ofReal (square
        (radialDeriv v n t (h : ℝ) +
          (Tn n (prof v n t) (h : ℝ) -
            (1 / 2 : ℂ) • extend (prof v n t) (h : ℝ)))) := by
  let H : ℝ → C24 := fun phi k =>
    ((Jsign (slot k) * KWA3OutputL2.unpack
      (KWEnergyStepC3H2Model315.H2 v (spatialPoint (Real.exp t) h phi))
      (Jrow (slot k)) (fibre k) : ℝ) : ℂ)
  let B : ℝ → C24 := fun phi => mv (M (h : ℝ)).transpose (mv (Uinv phi) (H phi))
  let e : ℝ := Real.exp (3 * t / 2)
  let W : ℝ → C24 := fun phi => (e : ℂ) • B phi
  let F : ℝ → C24 := fun phi => mv (U phi) (W phi)
  have hH : Continuous H := signed_H_continuous v hv t h hh
  have hB : ∀ k, Continuous (fun phi => B phi k) := by
    apply continuous_mv
    exact continuous_variable_mv Uinv H
      (fun i j => inverse_entry_continuous i j)
      (fun i => (continuous_apply i).comp hH)
  have hW : ∀ k, Continuous (fun phi => W phi k) :=
    fun k => continuous_const.mul (hB k)
  have hU : ∀ i j, Continuous (fun phi => U phi i j) := by
    intro i j
    simpa only [CPhysFrameTranspose132.Uinv_eq_transpose, Matrix.transpose_apply]
      using inverse_entry_continuous j i
  have hF : Continuous F := continuous_pi (continuous_variable_mv U W hU hW)
  have hp : Function.Periodic F (2 * Real.pi) := by
    intro phi
    simp only [F, W, B, H, Uinv, CPhysFramePeriodicity057.U_periodic phi,
      spatialPoint_periodic (Real.exp t) h phi]
  have hi (phi : ℝ) : Uinv phi * U phi = (1 : Mat24) := by
    rw [CPhysFrameTranspose132.Uinv_eq_transpose]
    exact (CPhysFrameTranspose132.U_orthogonal phi).1
  have ht (phi : ℝ) : mv (Uinv phi) (F phi) = W phi := by
    dsimp only [F]
    rw [← mv_mul, hi, mv_one]
  have hc (n : ℤ) :
      (fun k : Fin 24 => (fourierNormalization : ℂ) *
        (∫ phi in (0 : ℝ)..(2 * Real.pi),
          phase (-n) phi * mv (Uinv phi) (F phi) k)) =
      radialDeriv v n t (h : ℝ) +
        (Tn n (prof v n t) (h : ℝ) -
          (1 / 2 : ℂ) • extend (prof v n t) (h : ℝ)) := by
    have ho := original_h2_fourier_coefficient v hv n t h hh
    simp only at ho
    calc
      _ = (fun k : Fin 24 => ((Real.exp (3 * t / 2) * fourierNormalization : ℝ) : ℂ) *
          (∫ phi in (0 : ℝ)..(2 * Real.pi), phase (-n) phi * B phi k)) := by
        ext k
        simp only [ht, W, Pi.smul_apply, smul_eq_mul]
        have heq : (fun phi => phase (-n) phi * ((e : ℂ) * B phi k)) =
            (fun phi => (e : ℂ) * (phase (-n) phi * B phi k)) := by
          funext phi
          ring
        rw [heq, intervalIntegral.integral_const_mul]
        simp only [Complex.ofReal_mul, e]
        ring
      _ = _ := by
        simpa only [H, B, sub_eq_add_neg, add_assoc] using ho
  have hs (phi : ℝ) : square (F phi) =
      Real.exp (3 * t) * ‖KWEnergyStepC3H2Model315.H2 v
        (spatialPoint (Real.exp t) h phi)‖ ^ 2 := by
    change square (mv (U phi) ((Real.exp (3 * t / 2) : ℂ) • B phi)) = _
    rw [CPhysFrameSquareIsometry132.square_mv_U, square_real_smul,
      exp_amplitude_square]
    have ho := CPhysSignedOutputFrameSquare225.signed_output_frame_square
      (h : ℝ) phi h.property.1 hh
      (KWEnergyStepC3H2Model315.H2 v (spatialPoint (Real.exp t) h phi))
    simp only at ho
    rw [show square (B phi) = _ from ho]
  have hpv := CPhysPeriodicFrameParseval135.periodic_frame_parseval F hF hp
  calc
    _ = ∫⁻ phi : ℝ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (square (F phi)) := by
      apply lintegral_congr
      intro phi
      rw [hs, ENNReal.ofReal_mul (Real.exp_pos (3 * t)).le]
    _ = _ := by
      rw [← hpv]
      apply tsum_congr
      intro n
      rw [hc]

end CPhysOriginalOutputAngularParseval225
