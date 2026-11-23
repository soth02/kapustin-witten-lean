import Input3WeightedPhysicalUniqueness
import Input3OneSidedFieldBounds

open Set Filter KWTargetPerturbation KWMW268 KWFmu370 KWOneSided419
open KWXprimeU0 (flat vplusQ vminusSt PiPlus)
open KWXprimeU1 (TraceBC)
open MWLitLprimePhysicalLinearMap772
open Input3OneSidedAction (weight)
open Input3WeightedUniqueness
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3WeightedCriticalControl

noncomputable def vec : Fin 24 → ℚ := Pi.single 0 1-vplusQ
noncomputable def v : St := flat.symm (fun i => (vec i:ℝ))
noncomputable def U (p : Point) : St := (p 3)⁻¹ • v

theorem physical_vector : v=vminusSt := by
  rw [v,← KWXprimeU0.PiPlus_compl_e0,LinearMap.sub_apply,LinearMap.id_apply,KWXprimeU0.PiPlus_e0]
  have h : (fun i => (vec i:ℝ)) = (Pi.single 0 1:Fin 24→ℝ) - (fun i => (vplusQ i:ℝ)) := by
    funext i
    by_cases hi : i=0 <;> simp [vec,hi]
  rw [h,map_sub,KWXprimeU0.flat_symm_e0]
  congr 1
  rw [KWXprimeU0.flat_symm_apply, KWXprimeU0.vplusSt]
  refine Prod.ext ?_ ?_ <;> funext i c <;> fin_cases i <;> fin_cases c <;>
    simp (config := {decide := true}) [vplusQ]

theorem row_law : Mop 3 v = B1op v := by
  have h : (KWXprimeU0.M 3).mulVec vec=KWXprimeU0.B1.mulVec vec := by decide +kernel
  apply flat.injective
  rw [MWLitSpModeOdeIffLphysSlabLean805.flat_Mop,MWLitSpModeOdeIffLphysSlabLean805.flat_B1op]
  simp only [v,LinearEquiv.apply_symm_apply]
  funext i
  have e := congrArg (fun t : Fin 24→ℚ => (t i:ℝ)) h
  simpa [Matrix.mulVec,dotProduct,MWLitSpModeContract784.cast24] using e

theorem reg : ContDiffOn ℝ 1 U KWMW272.Slab := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hh := (contDiff_apply ℝ ℝ (3:Fin 4)).contDiffAt (x:=p) (n:=1)
  exact (hh.inv hp.1.ne').smul contDiffAt_const

theorem slots (p : Point) (hp : p∈KWMW272.Slab) (i : Fin 4) :
    fderiv ℝ U p (Pi.single i 1)=(-((p 3)^2)⁻¹ * (Pi.single i (1:ℝ) : Point) 3) • v := by
  have H := (hasDerivAt_inv (x:=p 3) hp.1.ne').hasFDerivAt.comp p (hasFDerivAt_apply (𝕜:=ℝ) (3:Fin 4) p)
  have h := (H.smul_const v).fderiv
  change (fderiv ℝ (fun q : Point => (q 3)⁻¹ • v) p) (Pi.single i 1) = _
  simp only [Function.comp_def] at h
  rw [h]
  simp [ContinuousLinearMap.smulRight_apply,mul_comm]

theorem zero (k : ℕ) : EqOn (lphysSlab U) 0 (Q0box k) := by
  intro p hp
  simp only [lphysSlab,Jop_apply,slots p hp.2,Fin.sum_univ_four,Pi.single_apply,Fin.reduceEq,if_true,if_false,
    mul_zero,mul_one,zero_smul,map_zero,zero_add,U,map_smul,smul_smul,row_law]
  rw [← add_smul,show -((p 3)^2)⁻¹ + (p 3)⁻¹*(p 3)⁻¹=0 by ring,zero_smul]
  rfl

theorem critical_state (k : ℕ) : ContDiffOn ℝ 1 U KWMW272.Slab ∧ KWGraph545.PeriodicInterior k U ∧
    Growth k (-1) U ∧ TraceBC U ∧ EqOn (lphysSlab U) 0 (Q0box k) ∧ ¬ EqOn U 0 (Q0box k) := by
  refine ⟨reg,Input3AllPeriodRealization.same_periodic (fun p q h => by simp only [U,h]) k,⟨‖v‖,?_⟩,?_,zero k,?_⟩
  · intro p hp
    simp only [weight,Real.rpow_neg_one,inv_inv,U,smul_smul,norm_smul,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (rS1_pos hp.2.1).le (inv_nonneg.mpr hp.2.1.le))]
    exact (mul_le_mul_of_nonneg_right (show rS1 (p 3)*(p 3)⁻¹≤1 by
      rw [←div_eq_mul_inv,div_le_one hp.2.1];exact Input3OneSidedCut.rS1_le_y _) (norm_nonneg _)).trans_eq (one_mul _)
  · intro x
    have h : (fun y => PiPlus (U (KWXprimeU1.atHeight x y))) = fun _ : ℝ => (0:St) := by
      funext y;rw [U,map_smul,physical_vector,KWXprimeU0.PiPlus_vminus,smul_zero]
    rw [h]
    exact tendsto_const_nhds
  · intro h
    have he := h (Input3AllPeriodRealization.center_in k (s:=1) (by constructor <;> norm_num))
    have hh := congrArg (fun a : St => KWXprimeU0.flat a 0) he
    norm_num [U,Input3PhysicalKernel.pt_height,v,vec,vplusQ] at hh

end Input3WeightedCriticalControl
