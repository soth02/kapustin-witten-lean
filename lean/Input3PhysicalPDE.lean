import Input3PhysicalDerivative
import Input3NormalSeam
import Input3OriginalFiveRowResidual

open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 Filter MWLitLprimePhysicalLinearMap772
open scoped Topology BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

theorem normal_derivative (p q : Point) (h : Guard p q) :
    HasDerivAt (fun t : ℝ => physical 0 (p + Pi.single 3 t) q)
      ((p 3)⁻¹ • physical 4 p q) 0 := by
  let r := disp p q
  have hmat : HasDerivAt (fun t : ℝ => realRow 0 r (p 3 + t) (q 3))
      ((p 3)⁻¹ • realRow 4 r (p 3) (q 3)) 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    apply hasDerivAt_pi.mpr
    intro l
    have hd := Input3NormalReconstruction.normal_derivative h.1.1 h.1.2 h.2.1.1 h.2.1.2 r k l
      ((guard_iff p q).1 h.2.2)
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p 3) hd
    have hshift : HasDerivAt (fun t : ℝ => p 3 + t) 1 0 := (hasDerivAt_id 0).const_add _
    have htime := hr.scomp_of_eq (0 : ℝ) hshift (add_zero _).symm
    simpa only [Function.comp_def, map_smul, one_smul] using htime
  rw [onGuard _ _ _ h.1 h.2.1 h.2.2, ← map_smul]
  apply (lift_derivative hmat).congr_of_eventuallyEq
  filter_upwards [near_guard p q h 3] with t ht
  have hdisp : disp (p + Pi.single 3 t) q = r := by
    funext a
    have ha : a.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last a
    simp [r, disp, Pi.single_apply, ha, Ne.symm ha]
  rw [onGuard _ _ _ ht.1 ht.2.1 ht.2.2, hdisp]
  simp

/-- The four actual evaluation-coordinate derivatives of the guarded kernel. -/
theorem coordinate_derivative (p q : Point) (h : Guard p q) (j : Fin 4) :
    HasDerivAt (fun t : ℝ => physical 0 (p + Pi.single j t) q)
      ((p 3)⁻¹ • physical j.succ p q) 0 := by
  refine Fin.lastCases ?_ (fun a => ?_) j
  · exact normal_derivative p q h
  · exact tangential_derivative p q h a

theorem differentiated_residual (p q : Point) (h : Guard p q) (v : KWFmu370.St) :
    Jop ((∑ j : Fin 4, Mop j ((p 3) •
      deriv (fun t : ℝ => physical 0 (p + Pi.single j t) q v) 0)) + B1op (physical 0 p q v)) = 0 := by
  have hd (j : Fin 4) : (p 3) • deriv (fun t : ℝ => physical 0 (p + Pi.single j t) q v) 0 =
      physical j.succ p q v := by
    let E := ContinuousLinearMap.apply ℝ KWFmu370.St v
    have he := E.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => physical 0 (p + Pi.single j t) q) 0
      (coordinate_derivative p q h j)
    change (p 3) • deriv (E ∘ fun t : ℝ => physical 0 (p + Pi.single j t) q) 0 = _
    rw [he.deriv, map_smul, smul_inv_smul₀ (ne_of_gt h.1.1)]
    rfl
  simpa only [hd] using Input3FiveRowResidual.physical_residual p q h v

end Input3PhysicalKernel
