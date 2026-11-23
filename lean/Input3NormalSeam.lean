import Input3NormalReconstruction
import Input3VerticalODE
import Input3KernelEntryContinuity
import Input3GuardNeighborhood
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open KWTargetPerturbation Input3SeparatedKernel GmOffDiagSym159 GmOffDiagOverlap159 Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3NormalReconstruction

/-- The continuity of the actual value and normal rows removes the equal-height seam
whenever a horizontal coordinate differs modulo the period. -/
theorem guarded_of_modes (hmode : ModeDerivative) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (r : Tangent) (k l : Fin 24)
    (hguard : (∃ a : Fin 3, ¬ ∃ m : ℤ, r a = 6 * (m : ℝ)) ∨ y ≠ s) :
    HasDerivAt (fun t : ℝ => kernel 0 t s r k l) ((y⁻¹ : ℝ) • kernel 4 y s r k l) y := by
  by_cases hn : y ≠ s
  · exact separated_of_modes hmode hy hy4 hs hs4 hn r k l
  push_neg at hn
  subst y
  obtain ⟨a,ha⟩ := hguard.resolve_right (not_not_intro rfl)
  have hA := (GmLiftHR270.hr_dom270 a r).1 ha
  let F (t : ℝ) := kernel 0 t s r k l
  let D (t : ℝ) := t⁻¹ • kernel 4 t s r k l
  have ht : ContinuousAt (fun t : ℝ => ((t,s),r)) s :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
  have hc (i : Fin 5) : ContinuousAt (fun t : ℝ => kernel i t s r k l) s :=
    (Input3KernelEntryContinuity.at_nonlattice i hs hs4 hs hs4 r a hA k l).comp (f := fun t : ℝ => ((t,s),r)) ht
  have hF : ContinuousAt F s := hc 0
  have hD : ContinuousAt D s := (continuousAt_id.inv₀ hs.ne').smul (hc 4)
  have R (t : ℝ) (ht : t ∈ Ioo s 4) : HasDerivAt F (D t) t :=
    separated_of_modes hmode (hs.trans ht.1) ht.2 hs hs4 ht.1.ne' r k l
  have L (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt F (D t) t :=
    separated_of_modes hmode ht.1 (ht.2.trans hs4) hs hs4 ht.2.ne r k l
  have hR : HasDerivWithinAt F (D s) (Ici s) s :=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (R t ht).differentiableAt.differentiableWithinAt) hF.continuousWithinAt
      (Ioo_mem_nhdsGT hs4) ((tendsto_inf_left hD).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hs4] with t ht using (R t ht).deriv.symm))
  have hL : HasDerivWithinAt F (D s) (Iic s) s :=
    hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (L t ht).differentiableAt.differentiableWithinAt) hF.continuousWithinAt
      (Ioo_mem_nhdsLT hs) ((tendsto_inf_left hD).congr' (by
        filter_upwards [Ioo_mem_nhdsLT hs] with t ht using (L t ht).deriv.symm))
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR

theorem modes : ModeDerivative := by
  intro s _ _ n k l y hy _ hne
  simpa only [Complex.real_smul] using Input3VerticalODE.coeff_deriv n (s := s) hy hne k l

theorem normal_derivative {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s) (hs4 : s < 4)
    (r : Tangent) (k l : Fin 24) (hguard : (∃ a : Fin 3, ¬ ∃ m : ℤ, r a = 6 * (m : ℝ)) ∨ y ≠ s) :
    HasDerivAt (fun t : ℝ => kernel 0 t s r k l) ((y⁻¹ : ℝ) • kernel 4 y s r k l) y :=
  guarded_of_modes modes hy hy4 hs hs4 r k l hguard

end Input3NormalReconstruction
