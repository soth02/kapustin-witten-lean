import Input3OriginalPiX

open KWTargetPerturbation KWXprimeU1 MeasureTheory Set
open Input3FiniteChart (Space angle)
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors
open KWFmu370 (St)
open MWLitSpModeContract784 (modeKernel modeProjFun cellPoint phase)
set_option autoImplicit false
noncomputable section
namespace Input3ModeCommutation

theorem represented_moment (n : Label) {U H : Point → St} (hU : EqOn U H Q)
    (p : Point) (hs : p 3 ∈ band) :
    modeProjFun n H p = moment n (fun j => p j.castSucc) U (p 3) := by
  unfold modeProjFun moment
  rw [cell,CubeOrthogonality1160.Q_eq]
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
  intro z hz
  change weight n (fun j => p j.castSucc) z • H (cellPoint z (p 3)) = _
  rw [← hU (MWLitOriginalXprimeSliceIntegrability910.cellPoint_mem_Q0box hz hs),cellPoint_eq]

theorem all_samples (n : Label) : ∃ t : Space, ∀ (U : Point → St), ContinuousOn U KWMW272.Slab →
    ∀ p : Point, p 3 ∈ band → candidate n t U p = moment n (fun j => p j.castSucc) U (p 3) := by
  by_cases hn : n=0
  · subst n
    refine ⟨0,fun U _ p _ => ?_⟩
    simp [candidate,lift,MWLitSpModeLiftRhoBoundLean790.phase_zero,moment,weight,modeKernel]
  obtain ⟨t,_,ht⟩ := Input3FiniteChart.interior_quarter n hn
  refine ⟨t,fun U hc p hs => ?_⟩
  let x : Space := fun j => p j.castSucc
  let a := Real.cos (phase n p)
  let b := Real.sin (phase n p)
  let K := fun (r z : Space) => weight n r z • U (pt z (p 3))
  have he (z : Space) : K x z = a • K 0 z + b • K t z := by
    dsimp only [K,weight,a,b]
    rw [Input3FiniteChart.kernel_samples hn ht x z,add_smul,smul_smul,smul_smul]
    rfl
  change a • ((1/216:ℝ) • ∫ z in cell,K 0 z) + b • ((1/216:ℝ) • ∫ z in cell,K t z) =
    (1/216:ℝ) • ∫ z in cell, K x z
  simp_rw [he]
  have h0 : IntegrableOn (fun z => a • K 0 z) cell := (slice_int n 0 U hc hs).smul a
  have h1 : IntegrableOn (fun z => b • K t z) cell := (slice_int n t U hc hs).smul b
  rw [integral_add h0 h1,
    integral_smul,integral_smul,smul_add]
  module

theorem weight_height (n : Label) (x : Space) (U : Point → St) (s : ℝ) :
    moment n x (fun p => p 3 • U p) s = s • moment n x U s := by
  simp only [moment,pt_height]
  simp_rw [smul_comm (weight n x _) s,integral_smul,smul_comm (1/216:ℝ) s]

theorem weighted_candidate (n : Label) (t : Space) (U : Point → St) (p : Point) :
    candidate n t (fun q => q 3 • U q) p = p 3 • candidate n t U p := by
  simp only [candidate,lift,weight_height,smul_add]
  module

theorem lift_cont (n : Label) {f g : ℝ → St} (hf : ContinuousOn f band) (hg : ContinuousOn g band) :
    ContinuousOn (lift n f g) KWMW272.Slab := by
  have hφ : Continuous (phase n) := by
    unfold phase
    fun_prop
  have hY : Continuous (fun p : Point => p 3) := continuous_apply _
  exact ((Real.continuous_cos.comp hφ).continuousOn.smul (hf.comp hY.continuousOn (fun _ hp => hp))).add
    ((Real.continuous_sin.comp hφ).continuousOn.smul (hg.comp hY.continuousOn (fun _ hp => hp)))

end Input3ModeCommutation
