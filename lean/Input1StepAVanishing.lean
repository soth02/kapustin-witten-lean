import Input1StepALimitApplication
import Input1StepAConeRows
import Input1StepAProjectedDecoupling
import Input1SphereEq075
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
open Input1ProjectedHardy Input1StepALimitApplication Input1StepAConeRows
open scoped ContDiff
namespace Input1StepAVanishing

theorem local_equation (lambda : ℝ) (H : E → V)
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0) :
    LocalSphereEquation lambda (projectedCone lambda H) := by
  intro u D hD p hp hgerm
  have hang := Input1SphereEq075.sphere_operator lambda (projectedCone lambda H)
    (smooth lambda H hs) (fun c hc x _ => projected_scaling lambda H c hc x) u D hD p hp hgerm
  have hcart := Input1StepAProjectedDecoupling.projected_equation_on_cone
    (Input1SameClass.cone lambda H) hs hXi p.val hp
  exact hang.trans (congrArg (fun v : V => v - (lambda * (lambda - 1)) • projectedCone lambda H p.val) hcart)

/-- Both original Lie-algebra rows vanish at every positive cone point, including at
the two spectral endpoints. All field hypotheses are supplied by the same disk package. -/
theorem stepA (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (z : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 z) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0)
    (q : Space) (hq : 0 < q 2) :
    (∀ j : Fin 3, Input1SameClass.cone lambda H q (2,j) = 0) ∧
    (∀ j : Fin 3, Input1SameClass.cone lambda H q (7,j) = 0) :=
  rows_of_trace lambda H (vanish_projected_trace lambda hl hu z f0 hf hclass H hae hs
    (local_equation lambda H hs hXi)) q hq

end Input1StepAVanishing
#print axioms Input1StepAVanishing.local_equation
#print axioms Input1StepAVanishing.stepA
