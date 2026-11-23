import Input3FiveRowResidual
import Input3GuardDensity
import Input3LiteralHR

open KWTargetPerturbation GmOffDiagSym159 Input3PhysicalKernel
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3FiveRowResidual

/-- Complex coordinate matrix of an operator on the original real fibre. -/
def fibreMatrix (L : KWFmu370.St →L[ℝ] KWFmu370.St) : M24 :=
  fun k l => ((KWXprimeU0.flat (L (KWXprimeU0.flat.symm (Pi.single l 1))) k : ℝ) : ℂ)

private theorem continuous_fibreMatrix : Continuous fibreMatrix := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro l
  exact Complex.continuous_ofReal.comp ((continuous_apply k).comp
    (KWXprimeU0.flat.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.clm_apply (continuous_const (y := KWXprimeU0.flat.symm (Pi.single l 1))))))

theorem fibreMatrix_physical (i : Fin 5) (p q : Point) (hg : Guard p q) :
    fibreMatrix (physical i p q) = complexRow i (p 3,q 3) (disp p q) := by
  ext k l
  exact physical_entry i p q hg k l

private theorem matrixRow_continuous (i : Fin 5) :
    ContinuousOn (fun pq : Point × Point => fibreMatrix (physical i pq.1 pq.2))
      {pq | Guard pq.1 pq.2} := by
  have hc : ContinuousOn (fun pq : Point × Point => physical i pq.1 pq.2)
      {pq | Guard pq.1 pq.2} :=
    GmLiftAssy269.assy_cont269 rT guard_iff (realRow i) (Input3LiteralHR.literal_hr_cont i)
      (physical i) (onGuard i)
  exact continuous_fibreMatrix.comp_continuousOn hc

private theorem residual_continuous {X : Type*} [TopologicalSpace X] {S : Set X}
    (R : Fin 5 → X → M24) (hR : ∀ i, ContinuousOn (R i) S) :
    ContinuousOn (fun x => residual (fun i => R i x)) S := by
  have hA : ContinuousOn (fun _ : X => Ac) S := continuousOn_const
  have hJ (j : Fin 3) : ContinuousOn (fun _ : X => Jc j) S := continuousOn_const
  exact ((hR 4).sub (hA.mul (hR 0))).add
    ((((hJ 0).mul (hR 1)).add ((hJ 1).mul (hR 2))).add ((hJ 2).mul (hR 3)))

private theorem residual_separated_physical (p q : Point) (hg : Guard p q) (hne : p 3 ≠ q 3) :
    residual (fun i => fibreMatrix (physical i p q)) = 0 := by
  rw [show (fun i => fibreMatrix (physical i p q)) =
      (fun i => complexRow i (p 3,q 3) (disp p q)) from funext (fun i => fibreMatrix_physical i p q hg)]
  exact separated hg.1.1 hg.1.2 hg.2.1.1 hg.2.1.2 hne (disp p q)

/-- The five fibre-operator rows satisfy the normalized algebraic identity also
across the equal-height, horizontally separated seam of the torus slab. -/
theorem guarded (p q : Point) (hg : Guard p q) :
    residual (fun i => fibreMatrix (physical i p q)) = 0 := by
  let R (i : Fin 5) (pq : Point × Point) : M24 := fibreMatrix (physical i pq.1 pq.2)
  let F (pq : Point × Point) : M24 := residual (fun i => R i pq)
  have hF : ContinuousOn F {pq | Guard pq.1 pq.2} :=
    residual_continuous R matrixRow_continuous
  have hzero : ContinuousOn (fun _ : Point × Point => (0 : M24)) {pq | Guard pq.1 pq.2} :=
    continuousOn_const
  have he := Input3GuardDensity.eqOn_guard hF hzero residual_separated_physical
  exact he (x := (p,q)) hg

/-- The same identity in the matrix reconstruction of the five fixed Fourier rows. -/
theorem guarded_rows (p q : Point) (hg : Guard p q) :
    residual (fun i => complexRow i (p 3,q 3) (disp p q)) = 0 := by
  simpa only [fibreMatrix_physical _ p q hg] using guarded p q hg

end Input3FiveRowResidual
