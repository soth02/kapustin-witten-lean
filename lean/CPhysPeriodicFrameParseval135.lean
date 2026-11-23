import CPhysFrameSquareIsometry132
import CPhysNormalizedCircleParseval132
import CPhysInverseContinuity059
import CPhysFramePeriodicity057
import Mathlib.Topology.Instances.AddCircle

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysPeriodicFrameParseval135

/-- One frame-twisted coordinate of a physical vector field. -/
private theorem coord_continuous (f : ℝ → KWCPhys363.C24) (hf : Continuous f) (k : Fin 24) :
    Continuous (fun φ : ℝ => KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k) := by
  unfold KWCPhys363.mv
  refine continuous_finset_sum _ (fun i _ => ?_)
  have hU : Continuous KWCPhys363.Uinv := CPhysInverseContinuity059.Uinv_continuous
  have hUki : Continuous (fun φ : ℝ => KWCPhys363.Uinv φ k i) :=
    (continuous_apply i).comp ((continuous_apply k).comp hU)
  exact (Complex.continuous_ofReal.comp hUki).mul ((continuous_apply i).comp hf)

private theorem coord_periodic (f : ℝ → KWCPhys363.C24)
    (hp : Function.Periodic f (2 * Real.pi)) (k : Fin 24) :
    Function.Periodic (fun φ : ℝ => KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k)
      (2 * Real.pi) := by
  intro φ
  simp only [KWCPhys363.Uinv, CPhysFramePeriodicity057.U_periodic φ, hp φ]

/-- The coordinate as a continuous function on the circle of length `2π`. -/
private noncomputable def coordCircle (f : ℝ → KWCPhys363.C24) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (k : Fin 24) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨(coord_periodic f hp k).lift,
    (coord_continuous f hf k).quotient_liftOn' _⟩

private theorem coordCircle_coe (f : ℝ → KWCPhys363.C24) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (k : Fin 24) (φ : ℝ) :
    coordCircle f hf hp k (φ : AddCircle (2 * Real.pi)) =
      KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k := rfl

theorem periodic_frame_parseval
    (f : ℝ → KWCPhys363.C24) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWCPhys363.phase (-n) φ *
            KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k)))) =
      ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (KWCPhys363.square (f φ)) := by
  -- scalar Parseval for each frame-twisted coordinate
  have hpar : ∀ k : Fin 24,
      (∑' n : ℤ, ENNReal.ofReal
        (‖(KWCPhys363.fourierNormalization : ℂ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            KWCPhys363.phase (-n) φ *
              KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k)‖ ^ 2)) =
        ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (‖KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k‖ ^ 2) := by
    intro k
    have h := CPhysNormalizedCircleParseval132.normalized_circle_parseval
      (coordCircle f hf hp k)
    simpa only [coordCircle_coe] using h
  -- the frame preserves the literal coordinate square
  have hrhs : (fun φ : ℝ => ENNReal.ofReal (KWCPhys363.square (f φ))) =
      fun φ => ∑ k : Fin 24,
        ENNReal.ofReal (‖KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k‖ ^ 2) := by
    funext φ
    rw [← CPhysFrameSquareIsometry132.square_mv_Uinv φ (f φ), KWCPhys363.square,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  have hlhs : ∀ n : ℤ, ENNReal.ofReal (KWCPhys363.square
      (fun k : Fin 24 => (KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWCPhys363.phase (-n) φ *
            KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k))) =
      ∑ k : Fin 24, ENNReal.ofReal
        (‖(KWCPhys363.fourierNormalization : ℂ) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            KWCPhys363.phase (-n) φ *
              KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k)‖ ^ 2) := by
    intro n
    rw [KWCPhys363.square, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin 24)), Measurable (fun φ : ℝ =>
      ENNReal.ofReal (‖KWCPhys363.mv (KWCPhys363.Uinv φ) (f φ) k‖ ^ 2)) :=
    fun k _ => ((coord_continuous f hf k).norm.pow 2).measurable.ennreal_ofReal
  simp_rw [hlhs]
  rw [hrhs, lintegral_finset_sum _ hmeas,
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact Finset.sum_congr rfl (fun k _ => hpar k)

end CPhysPeriodicFrameParseval135
