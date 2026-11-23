import A1PullbackJets

/-! Concrete coordinate-pullback controls. These fields are fixtures for
the derivative formula, not KW solutions or compact-core competitors. -/
noncomputable section
namespace KWA1CoefficientControls
open KWTargetPerturbation KWStaticKWAlgebra
open KWStaticKWReconstruction (derivatives)
open KWStaticKWDerivatives (coordDeriv)
open KWA1Operator KWOperatorConjugation

def dilation (p:Point) : Point := (2:ℝ) • p
def coordinateField (p:Point) : Fields :=
  fun i k=>if i=0 ∧ k=0 then p 0 else 0

theorem dilation_pullback (p:Point) :
    oneFormPullback dilation coordinateField p 0 0=4*p 0 := by
  have hd:fderiv ℝ dilation p=(2:ℝ) • ContinuousLinearMap.id ℝ Point:=by
    exact ((hasFDerivAt_id p).const_smul (2:ℝ)).fderiv
  simp [oneFormPullback,hd,coordinateVector,coordinateField,dilation,
    Pi.single_apply,Fin.sum_univ_succ]
  ring

/-- Dropping the inverse-Jacobian action on the derivative direction would
produce2 instead of4 in this actual coordinate example. -/
theorem dilation_derivative :
    derivatives (oneFormPullback dilation coordinateField) (0:Point) 0 0 0=4 := by
  change deriv (fun t:ℝ=>oneFormPullback dilation coordinateField
    (Function.update (0:Point) 0 t) 0 0) 0=4
  simp_rw [dilation_pullback,Function.update_self]
  simpa using ((hasDerivAt_id (0:ℝ)).const_mul 4).deriv

def interiorPoint : Point := ![0,0,0,1]

private theorem coordinate_diagonal (i:Fin 4) :
    derivatives coordinateField interiorPoint i i 0=if i=0 then 1 else 0 := by
  fin_cases i
  · change deriv (fun t:ℝ=>t) 0=1
    exact (hasDerivAt_id (0:ℝ)).deriv
  · change deriv (fun _:ℝ=>(0:ℝ)) 0=0
    exact deriv_const _ _
  · change deriv (fun _:ℝ=>(0:ℝ)) 0=0
    exact deriv_const _ _
  · change deriv (fun _:ℝ=>(0:ℝ)) 1=0
    exact deriv_const _ _

theorem physical_gauge_nonzero (background:Correction) :
    physicalLinear background (coordinateField,0) interiorPoint 7 0=1 := by
  have hz:coordinateField interiorPoint=0:=by
    ext i k; simp [coordinateField,interiorPoint]
  simp [physicalLinear,gaugeS,cov,bracket,Matrix.vecHead,coordinate_diagonal,hz]

/-- At a genuine interior point the actual static first-order row is
nonzero, so replacing aligned-minus-static by aligned-plus-static changes
the zero-bend equation. This tests subtraction, not a KW solution. -/
theorem relative_sign_fixture (background:Correction) :
    interiorPoint∈halfSpace ∧
    (physicalLinear background (coordinateField,0) interiorPoint 7 0-
      physicalLinear background (coordinateField,0) interiorPoint 7 0)=0 ∧
    (physicalLinear background (coordinateField,0) interiorPoint 7 0+
      physicalLinear background (coordinateField,0) interiorPoint 7 0)=2 := by
  rw [physical_gauge_nonzero]
  norm_num [halfSpace,interiorPoint,Matrix.cons_val_three]

end KWA1CoefficientControls
