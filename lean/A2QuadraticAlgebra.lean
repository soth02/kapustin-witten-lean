import WeightedAugmentedSource
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The actual Cartesian KW quadratic term, with zero affine-gauge row.
Its bilinear polarization is constructed from the encoded component formulas.
No pointwise or functional bound is assumed. -/
noncomputable section
set_option maxHeartbeats 0
namespace KWA2QuadraticAlgebra
open KWStaticKWAlgebra KWOperatorConjugation KWTargetPerturbation
open KWAlignedAugmentedSource MeasureTheory
open scoped ENNReal

abbrev State := Fields × Fields

def quadratic (v:State) : Value :=
  ![kwRow v.1 v.2 0 0 0 1,kwRow v.1 v.2 0 0 0 2,
    kwRow v.1 v.2 0 0 0 3,kwRow v.1 v.2 0 0 1 2,
    kwRow v.1 v.2 0 0 1 3,kwRow v.1 v.2 0 0 2 3,
    codivergence v.1 v.2 0,0]

def polarization (u v:State) : Value :=
  (1/2:ℝ) •
  ![linearQ u.1 u.2 v.1 v.2 0 0 0 1,linearQ u.1 u.2 v.1 v.2 0 0 0 2,
    linearQ u.1 u.2 v.1 v.2 0 0 0 3,linearQ u.1 u.2 v.1 v.2 0 0 1 2,
    linearQ u.1 u.2 v.1 v.2 0 0 1 3,linearQ u.1 u.2 v.1 v.2 0 0 2 3,
    linearG u.1 u.2 v.1 v.2 0,0]

private theorem polarization_add_left (u v z:State) :
    polarization (u+v) z=polarization u z+polarization v z := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [polarization,linearQ,linearC,linearB,linearG,cov,hodge,bracket] <;> ring

private theorem polarization_smul_left (c:ℝ) (u v:State) :
    polarization (c • u) v=c • polarization u v := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [polarization,linearQ,linearC,linearB,linearG,cov,hodge,bracket] <;> ring

private theorem polarization_add_right (u v z:State) :
    polarization u (v+z)=polarization u v+polarization u z := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [polarization,linearQ,linearC,linearB,linearG,cov,hodge,bracket] <;> ring

private theorem polarization_smul_right (c:ℝ) (u v:State) :
    polarization u (c • v)=c • polarization u v := by
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [polarization,linearQ,linearC,linearB,linearG,cov,hodge,bracket] <;> ring

private def polarizationLinear : State →ₗ[ℝ] State →ₗ[ℝ] Value :=
  LinearMap.mk₂ ℝ polarization polarization_add_left polarization_smul_left
    polarization_add_right polarization_smul_right

def bilinear : State →L[ℝ] State →L[ℝ] Value :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (State →ₗ[ℝ] Value) ≃ₗ[ℝ] (State →L[ℝ] Value)).toLinearMap.comp
      polarizationLinear)

theorem bilinear_apply (u v:State) : bilinear u v=polarization u v := rfl

theorem quadratic_difference (u v:State) :
    quadratic u-quadratic v=bilinear (u+v) (u-v) := by
  rw [bilinear_apply]
  ext r k; fin_cases r <;> fin_cases k <;>
    simp [quadratic,polarization,linearQ,linearC,linearB,linearG,cov,
      kwRow,curvature,KWStaticKWAlgebra.exterior,codivergence,hodge,bracket] <;> ring

theorem weighted_difference (c:ℝ) (u v:State) :
    c • (quadratic u-quadratic v)=bilinear (c • (u+v)) (u-v) := by
  rw [quadratic_difference]
  simp

theorem bilinear_bound (u v:State) :
    ‖bilinear u v‖≤‖bilinear‖*‖u‖*‖v‖ := bilinear.le_opNorm₂ u v

theorem quadratic_gauge_zero (v:State) : quadratic v 7=0 := rfl

end KWA2QuadraticAlgebra
