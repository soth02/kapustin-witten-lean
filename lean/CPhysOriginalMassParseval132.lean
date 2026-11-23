import CPhysPeriodicFrameParseval135
import CPhysFrameSquareIsometry132
import CPhysNormalizedCircleParseval132
import CPhysSourceValueSmooth114
import CPhysInverseContinuity059
import CPhysFramePeriodicity057

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysOriginalMassParseval132

private theorem spatialPoint_continuous (r : ℝ) (h : KWCPhys363.Height) :
    Continuous (KWCPhys363.spatialPoint r h) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun φ : ℝ => r *
      (Real.sqrt (1 - (h : ℝ)^2) * Real.cos φ))
    fun_prop
  · change Continuous (fun φ : ℝ => r *
      (Real.sqrt (1 - (h : ℝ)^2) * Real.sin φ))
    fun_prop
  · change Continuous (fun _ : ℝ => r * (h : ℝ))
    exact continuous_const

private theorem spatialPoint_periodic (r : ℝ) (h : KWCPhys363.Height) :
    Function.Periodic (KWCPhys363.spatialPoint r h) (2 * Real.pi) := by
  intro φ
  simp only [KWCPhys363.spatialPoint, KWCPhys363.spherePoint,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem mv_const_mul (B : KWCPhys363.Mat24) (c : ℂ)
    (u : KWCPhys363.C24) (k : Fin 24) :
    KWCPhys363.mv B (fun i => c * u i) k = c * KWCPhys363.mv B u k := by
  unfold KWCPhys363.mv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem coefficient_eq_prof (v : KWA3StaticSlices.SliceCorrection)
    (n : ℤ) (t : ℝ) (h : KWCPhys363.Height) :
    (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), KWCPhys363.phase (-n) φ *
        KWCPhys363.mv (KWCPhys363.Uinv φ)
          (fun i => (Real.exp (t / 2) : ℂ) *
            (KWCPhys363.sourceValue v
              (KWCPhys363.spatialPoint (Real.exp t) h φ) i : ℂ)) k)) =
      KWCPhys363.prof v n t h := by
  funext k
  unfold KWCPhys363.prof
  simp_rw [mv_const_mul]
  have hi : (fun φ : ℝ => KWCPhys363.phase (-n) φ *
      ((Real.exp (t / 2) : ℂ) * KWCPhys363.mv (KWCPhys363.Uinv φ)
        (fun i => (KWCPhys363.sourceValue v
          (KWCPhys363.spatialPoint (Real.exp t) h φ) i : ℂ)) k)) =
      (fun φ : ℝ => (Real.exp (t / 2) : ℂ) *
        (KWCPhys363.phase (-n) φ * KWCPhys363.mv (KWCPhys363.Uinv φ)
          (fun i => (KWCPhys363.sourceValue v
            (KWCPhys363.spatialPoint (Real.exp t) h φ) i : ℂ)) k)) := by
    funext φ
    ring
  rw [hi, intervalIntegral.integral_const_mul]
  push_cast
  ring

theorem original_mass_parseval
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) :
    (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square (KWCPhys363.prof v n t h))) =
      ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (KWCPhys363.square
          (fun k : Fin 24 => (Real.exp (t / 2) : ℂ) *
            (KWCPhys363.sourceValue v
              (KWCPhys363.spatialPoint (Real.exp t) h φ) k : ℂ))) := by
  let w : ℝ → KWCPhys363.C24 := fun φ k => (Real.exp (t / 2) : ℂ) *
    (KWCPhys363.sourceValue v (KWCPhys363.spatialPoint (Real.exp t) h φ) k : ℂ)
  have hw : Continuous w := by
    apply continuous_pi
    intro k
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((CPhysSourceValueSmooth114.sourceValue_differentiable v hv k).continuous.comp
        (spatialPoint_continuous (Real.exp t) h)))
  have hp : Function.Periodic w (2 * Real.pi) := by
    intro φ
    dsimp [w]
    rw [spatialPoint_periodic (Real.exp t) h φ]
  have H := CPhysPeriodicFrameParseval135.periodic_frame_parseval w hw hp
  dsimp [w] at H
  simpa only [coefficient_eq_prof] using H
end CPhysOriginalMassParseval132
