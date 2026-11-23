import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import CoordinateLaplacian

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace BallMeanBinding1157
abbrev P := Fin 3 → ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)

def H : Set P := {z | 0 < z 2}
def qball (z : P) (r : ℝ) : Set P :=
  {w | ∑ j : Fin 3, (w j - z j)^2 < r^2}
def qclosedBall (z : P) (r : ℝ) : Set P :=
  {w | ∑ j : Fin 3, (w j - z j)^2 ≤ r^2}
def lap (h : P → ℝ) (z : P) : ℝ :=
  KWCoordinateLaplacian.laplacian (fun p => h ![p.1, p.2.1, p.2.2])
    (z 0, z 1, z 2)

/-- A statement diagnostic, not a proved mean-value theorem. -/
def MeanTarget : Prop := ∀ (h : P → ℝ),
  ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h H →
  (∀ z ∈ H, 0 ≤ lap h z) →
  ∀ z ∈ H, ∀ r : ℝ, 0 < r → r ≤ z 2 / 2 →
  (volume (qball z r)).toReal * h z ≤ ∫ w in qball z r, h w

theorem toPi_measure : MeasurePreserving (WithLp.equiv 2 P) :=
  PiLp.volume_preserving_equiv (Fin 3)
theorem toE_measure : MeasurePreserving (WithLp.equiv 2 P).symm :=
  PiLp.volume_preserving_equiv_symm (Fin 3)

theorem euc_volume (z : E) (r : ℝ) :
    volume (Metric.ball z r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) :=
  EuclideanSpace.volume_ball_fin_three z r

theorem volume_half_height_algebra (y : ℝ) :
    (Real.pi * 4 / 3) * (y / 2)^3 = Real.pi * y^3 / 6 := by ring

theorem weighted_coefficient_algebra (y : ℝ) (hy : 0 < y) :
    (6 / (Real.pi * y^3)) * (3*y/2)^4 = (243 / (8*Real.pi))*y := by
  field_simp
  <;> ring

theorem qball_member : (![0, 0, 2] : P) ∈ qball ![0, 0, 2] 1 := by
  norm_num [qball, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
theorem qball_nonmember : ¬ (![3/4, 3/4, 2] : P) ∈ qball ![0, 0, 2] 1 := by
  norm_num [qball, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
theorem qball_face_excluded : ¬ (![1, 0, 2] : P) ∈ qball ![0, 0, 2] 1 := by
  norm_num [qball, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
theorem qclosedBall_face_included : (![1, 0, 2] : P) ∈ qclosedBall ![0, 0, 2] 1 := by
  norm_num [qclosedBall, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
theorem floor_excluded : ¬ (![0, 0, 0] : P) ∈ H := by
  norm_num [H, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
theorem height_member : (![0, 0, 2] : P) ∈ H := by
  norm_num [H, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

end BallMeanBinding1157

set_option pp.fullNames true
#check @PiLp.volume_preserving_equiv
#check @PiLp.volume_preserving_equiv_symm
#check @MeasureTheory.MeasurePreserving.restrict_preimage
#check @MeasureTheory.MeasurePreserving.integral_comp
#check @EuclideanSpace.volume_ball_fin_three
#check @MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
#check @MeasureTheory.Measure.toSphere_real_apply_univ
#check @hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check @MeasureTheory.integral_divergence_of_hasFDerivWithinAt_off_countable
#check @KWCoordinateLaplacian.laplacian
#print BallMeanBinding1157.MeanTarget
