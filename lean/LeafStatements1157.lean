import Geometry1157
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace BallMeanBinding1157

def axis (i : Fin 3) : E := EuclideanSpace.single i 1
def trace (g : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun q => fderiv ℝ g q (axis i)) x (axis i)
def avgNumerator (g : E → ℝ) (a : E) (t : ℝ) : ℝ :=
  ∫ v in Metric.ball (0 : E) 1, g (a + t • v)
def radialIntegral (g : E → ℝ) (a : E) (t : ℝ) : ℝ :=
  ∫ v in Metric.ball (0 : E) 1, fderiv ℝ g (a + t • v) v
def weightedTrace (g : E → ℝ) (a : E) (t : ℝ) : ℝ :=
  ∫ v in Metric.ball (0 : E) 1, ((1 - ‖v‖^2)/2) * trace g (a + t • v)

/-- All four following definitions are unproved internal obligations, not suppliers. -/
def CoordinateBridgeStatement : Prop := ∀ (h : P → ℝ),
  ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h H →
  ∀ z ∈ H, trace (fun x => h (e x)) (e.symm z) = lap h z

def OneAxisChordStatement : Prop := ∀ (i : Fin 3) (g : E → ℝ) (U : Set E),
  IsOpen U → Metric.closedBall (0 : E) 1 ⊆ U →
  ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) g U →
  (∫ v in Metric.ball (0 : E) 1,
    (-(v i) * g v + ((1 - ‖v‖^2)/2) * fderiv ℝ g v (axis i))) = 0

def RadialDerivativeStatement : Prop := ∀ (g : E → ℝ) (U : Set E),
  IsOpen U → ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) g U →
  ∀ (a : E) (R : ℝ), 0 < R → Metric.closedBall a R ⊆ U →
  ∀ t ∈ Ioo (-R) R, HasDerivAt (avgNumerator g a) (radialIntegral g a t) t

def WeightedRadialStatement : Prop := ∀ (g : E → ℝ) (U : Set E),
  IsOpen U → ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) g U →
  ∀ (a : E) (R : ℝ), 0 < R → Metric.closedBall a R ⊆ U →
  ∀ t ∈ Ioo (0 : ℝ) R, radialIntegral g a t = t * weightedTrace g a t

theorem nonzero_hypothesis_witness : ∃ h : P → ℝ,
    ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h H ∧
    (∀ z ∈ H, 0 ≤ lap h z) ∧ h ![0, 0, 2] = 1 := by
  refine ⟨fun _ => 1, contDiff_const.contDiffOn, ?_, rfl⟩
  intro z hz
  change 0 ≤ deriv (deriv (fun _ : ℝ => (1 : ℝ))) (z 0) +
    deriv (deriv (fun _ : ℝ => (1 : ℝ))) (z 1) +
    deriv (deriv (fun _ : ℝ => (1 : ℝ))) (z 2)
  simp

end BallMeanBinding1157

set_option pp.fullNames true
#check @intervalIntegral.integral_eq_sub_of_hasDerivAt
#check @MeasureTheory.measurePreserving_piFinSuccAbove
#check @MeasureTheory.integral_prod_symm
#check @MeasureTheory.Measure.setIntegral_comp_smul
#check @MeasureTheory.integral_add_right_eq_self
#check @monotoneOn_of_deriv_nonneg
#check @ContDiffAt.fderiv_right
#check @PiLp.norm_sq_eq_of_L2
#print BallMeanBinding1157.CoordinateBridgeStatement
#print BallMeanBinding1157.OneAxisChordStatement
#print BallMeanBinding1157.RadialDerivativeStatement
#print BallMeanBinding1157.WeightedRadialStatement
