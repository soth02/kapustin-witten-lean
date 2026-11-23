import Input3GuardNeighborhood
import Input3GuardedTangential
open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

/-- Apply the fixed finite-dimensional change of fibre coordinates to an ordinary
matrix derivative. The local matrix norm is the finite product norm. -/
theorem lift_derivative {f : ℝ → Matrix (Fin 24) (Fin 24) ℝ}
    {A : Matrix (Fin 24) (Fin 24) ℝ} {t : ℝ} (h : HasDerivAt f A t) :
    HasDerivAt (fun u => GmLiftAssy269.liftL269 (f u)) (GmLiftAssy269.liftL269 A) t := by
  letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℝ) :=
    inferInstanceAs (NormedAddCommGroup (Fin 24 → Fin 24 → ℝ))
  letI : NormedSpace ℝ (Matrix (Fin 24) (Fin 24) ℝ) :=
    inferInstanceAs (NormedSpace ℝ (Fin 24 → Fin 24 → ℝ))
  let L : Matrix (Fin 24) (Fin 24) ℝ →L[ℝ] (KWFmu370.St →L[ℝ] KWFmu370.St) :=
    LinearMap.toContinuousLinearMap GmLiftAssy269.liftL269
  have hl : HasFDerivAt (fun A => L A) L (f t) := L.hasFDerivAt
  exact hl.comp_hasDerivAt (f := f) t h

/-- Differentiation in the evaluation point, in the continuous-operator norm of the
actual 775 real fibre. It includes equal source and evaluation heights off the diagonal. -/
theorem tangential_derivative (p q : Point) (h : Guard p q) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => physical 0 (p + Pi.single j.castSucc t) q)
      ((p 3)⁻¹ • physical j.succ.castSucc p q) 0 := by
  let r := disp p q
  have hmat : HasDerivAt (fun t : ℝ => realRow 0 (r + Pi.single j t) (p 3) (q 3))
      ((p 3)⁻¹ • realRow j.succ.castSucc r (p 3) (q 3)) 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    apply hasDerivAt_pi.mpr
    intro l
    have hd := Input3GuardedTangential.at_zero j h.1.1 h.1.2 h.2.1.1 h.2.1.2 r k l
      ((guard_iff p q).1 h.2.2)
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def, map_smul] using hr
  rw [onGuard _ _ _ h.1 h.2.1 h.2.2, ← map_smul]
  apply (lift_derivative hmat).congr_of_eventuallyEq
  filter_upwards [near_guard p q h j.castSucc] with t ht
  rw [onGuard _ _ _ ht.1 ht.2.1 ht.2.2, tangential_disp, GmLiftGeom268.height_shift268]

end Input3PhysicalKernel
