import Input3PhysicalPDE
import Input3CoordinateFrechet

open KWTargetPerturbation MWLitLprimePhysicalLinearMap772 Set
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

abbrev Op := KWFmu370.St →L[ℝ] KWFmu370.St

theorem eval_guard_open (q : Point) : IsOpen {p : Point | Guard p q} :=
  guard_open.preimage (continuous_id.prodMk continuous_const)

theorem partial_cont (q : Point) (j : Fin 4) :
    ContinuousOn (fun p : Point => (p 3)⁻¹ • physical j.succ p q) {p | Guard p q} := by
  have h1 : ContinuousOn (fun p : Point => (p 3)⁻¹) {p | Guard p q} :=
    (continuous_apply (3 : Fin 4)).continuousOn.inv₀ (fun _ h => ne_of_gt h.1.1)
  exact h1.smul ((continuousOn j.succ).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ h => h))

theorem frechet (q p : Point) (h : Guard p q) :
    HasFDerivAt (fun x : Point => physical 0 x q)
      (Input3CoordinateFrechet.total (fun j : Fin 4 => (p 3)⁻¹ • physical j.succ p q)) p :=
  Input3CoordinateFrechet.hasFDerivAt (E := Op) (U := {x : Point | Guard x q})
    (D := fun j x => (x 3)⁻¹ • physical j.succ x q) (F := fun x => physical 0 x q)
    (x := p) (eval_guard_open q) h (partial_cont q)
    (fun x hx j => coordinate_derivative x q hx j)

theorem kernel_C1 (q : Point) :
    ContDiffOn ℝ 1 (fun p : Point => physical 0 p q) {p | Guard p q} := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) (eval_guard_open q).uniqueDiffOn).2
  refine ⟨by simp, fun p => Input3CoordinateFrechet.total (fun j : Fin 4 => (p 3)⁻¹ • physical j.succ p q),
    contDiffOn_zero.mpr ?_, fun p h => (frechet q p h).hasFDerivWithinAt⟩
  apply continuousOn_finset_sum
  intro j _
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j
  exact ((ContinuousLinearMap.smulRightL ℝ Point Op) pr).continuous.comp_continuousOn (partial_cont q j)

theorem field_partial (q p : Point) (h : Guard p q) (v : KWFmu370.St) (j : Fin 4) :
    fderiv ℝ (fun x => physical 0 x q v) p (Pi.single j 1) = (p 3)⁻¹ • physical j.succ p q v := by
  let E := ContinuousLinearMap.apply ℝ KWFmu370.St v
  have hd := E.hasFDerivAt.comp (f := fun x => physical 0 x q) p (frechet q p h)
  change fderiv ℝ (E ∘ fun x => physical 0 x q) p (Pi.single j 1) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, Input3CoordinateFrechet.total_single, one_smul]
  rfl

/-- In the exact original pointwise operator of 772, each source fibre vector gives
a classical homogeneous solution everywhere off the true torus diagonal. -/
theorem lphysSlab_zero (p q : Point) (h : Guard p q) (v : KWFmu370.St) :
    MWLitLprimePhysicalLinearMap772.lphysSlab (fun x => physical 0 x q v) p = 0 := by
  unfold lphysSlab
  simp_rw [field_partial q p h v, map_smul]
  rw [← Finset.smul_sum, ← smul_add, map_smul, Input3FiveRowResidual.physical_residual p q h v, smul_zero]

end Input3PhysicalKernel
