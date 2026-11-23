import Input3WeightedRawDescent
import Input3WeightedHeightScalars
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWOneSided419
open Input3AllPeriodRealization (raw T_raw)
open Input3OneSidedCut (weighted)
open Input3FiniteForcing (fieldSlots)
open KWXprimeU1 (RhoD)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3WeightedRawDescent

theorem weighted_eq {k : ℕ} {μ : ℝ} {U : Point→St} {p : Point} (hp : p∈Q0box k) :
    weighted k μ (raw k U) p = valueFactor μ (p 3) • normalizedSlot μ U 0 p := by
  change (rS1 (p 3))^(-μ) • T268 k (raw k U) p=valueFactor μ (p 3) • ((p 3)^(-μ) • U p)
  rw [T_raw k U hp,smul_smul,value_identity μ hp.2.1]

theorem derivative {k : ℕ} (μ : ℝ) (U : Point→St) (hc : ContDiffOn ℝ 1 U Slab)
    {p : Point} (hp : p∈Q0box k) :
    DifferentiableAt ℝ (weighted k μ (raw k U)) p ∧ ∀ i : Fin 4,
      rS1 (p 3) • fderiv ℝ (weighted k μ (raw k U)) p (Pi.single i 1) =
        gradFactor μ (p 3) • normalizedSlot μ U i.succ p +
        lowerFactor μ i (p 3) • normalizedSlot μ U 0 p := by
  let y := p 3
  let m := fun z : Point => (rS1 (z 3))^(-μ)
  have hy : 0<y := hp.2.1
  have hU := (hc.contDiffAt (Slab_open.mem_nhds hp.2)).differentiableAt (by norm_num)
  let P : Point →L[ℝ] ℝ := ContinuousLinearMap.proj (3:Fin 4)
  have hP : HasFDerivAt (fun z : Point => z 3) P p := P.hasFDerivAt
  have hR : HasDerivAt rS1 (deriv rS1 y) y :=
    (show DifferentiableAt ℝ rS1 y from (rS1_contDiff (n:=1)).differentiable le_rfl y).hasDerivAt
  have hpow := (Real.hasDerivAt_rpow_const (p:=-μ) (Or.inl (rS1_pos hy).ne')).comp y hR
  have hm := hpow.hasFDerivAt.comp p hP
  have hdm : DifferentiableAt ℝ m p := hm.differentiableAt
  have eq : weighted k μ (raw k U) =ᶠ[𝓝 p] fun z => m z • U z :=
    Filter.eventuallyEq_of_mem ((KWL0321.Q0box_open k).mem_nhds hp)
      (fun z hz => congrArg (m z • ·) (T_raw k U hz))
  refine ⟨(hdm.smul hU).congr_of_eventuallyEq eq,?_⟩
  intro i
  have E : fderiv ℝ m p (Pi.single i 1)=((Pi.single i 1:Point) 3)*(((-μ)*(rS1 y)^(-μ-1))*deriv rS1 y) := by
    rw [show fderiv ℝ m p=_ from hm.fderiv];rfl
  rw [eq.fderiv_eq,fderiv_smul hdm hU,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_add,E]
  change rS1 y • ((m p) • fderiv ℝ U p (Pi.single i 1)) + _=
    gradFactor μ y • (y^(-μ) • (y • fderiv ℝ U p (Pi.single i 1))) + lowerFactor μ i y • (y^(-μ) • U p)
  simp only [smul_smul,grad_identity μ hy,lower_identity μ i hy]
  rw [←mul_assoc (gradFactor μ y) (y^(-μ)) y,grad_identity μ hy]

end Input3WeightedRawDescent
