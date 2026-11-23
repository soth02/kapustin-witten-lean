import KernelL8DifferenceNear
import KernelL8Potential

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWKernelL8Holder
open KWTargetPerturbation KWDiracKernel KWKernelL8Difference KWKernelL8Potential
open MeasureTheory Set Metric Real Filter
open scoped Topology

def holderConstant : ℝ := nearDifferenceConstant+farConstant

theorem holder_constant_nonneg : 0≤holderConstant :=
  add_nonneg near_difference_constant_nonneg far_constant_nonneg

theorem potential_difference_bound (epsilon : ℝ) (r c : Fin 8) (f : Point→ℝ)
    (hf : MemLp f 8) (hf1 : Integrable f) (x x' : Point) :
    |potential epsilon r c f x-potential epsilon r c f x'|≤
      holderConstant*(eLpNorm f 8 volume).toReal*‖x-x'‖^(1/2 : ℝ) := by
  by_cases he : x=x'
  · subst x'
    simp
  have hn := near_difference_pairing epsilon x x' he r c f hf
  have hfar := far_difference_pairing epsilon x x' he r c f hf
  have hi := potential_integrable epsilon r c f hf hf1 x
  have hi' := potential_integrable epsilon r c f hf hf1 x'
  have hd : (fun y=>kernel epsilon (x-y) r c*f y-kernel epsilon (x'-y) r c*f y)=
      (fun y=>(kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c)*f y) := by
    funext y; ring
  have hdi : Integrable (fun y=>(kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c)*f y) := by
    rw [←hd]; exact hi.sub hi'
  have hai : Integrable (fun y=>|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|) := by
    simpa only [norm_mul,Real.norm_eq_abs] using hdi.norm
  unfold potential
  rw [←integral_sub hi hi',hd]
  calc
    _ ≤ ∫y : Point,|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y| := by
      simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm
        (fun y=>(kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c)*f y)
    _ = (∫y in ball x (2*‖x-x'‖),|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|)+
      (∫y in farRegion x x',|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|) := by
      rw [←near_complement]
      exact (integral_add_compl measurableSet_ball hai).symm
    _ ≤ nearDifferenceConstant*‖x-x'‖^(1/2:ℝ)*(eLpNorm f 8 volume).toReal+
      farConstant*‖x-x'‖^(1/2:ℝ)*(eLpNorm f 8 volume).toReal := add_le_add hn.2 hfar.2
    _ = _ := by unfold holderConstant; ring

theorem potential_continuous (epsilon : ℝ) (r c : Fin 8) (f : Point→ℝ)
    (hf : MemLp f 8) (hf1 : Integrable f) : Continuous (potential epsilon r c f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y : Point=>holderConstant*(eLpNorm f 8 volume).toReal*
      ‖y-x‖^(1/2:ℝ)) := continuous_const.mul
    ((continuous_id.sub continuous_const).norm.rpow_const (fun _=>Or.inr (by norm_num)))
  have ht : Tendsto (fun y : Point=>holderConstant*(eLpNorm f 8 volume).toReal*
      ‖y-x‖^(1/2:ℝ)) (𝓝 x) (𝓝 0) := by simpa using hc.tendsto x
  apply squeeze_zero (fun _=>dist_nonneg) _ ht
  intro y
  simpa only [Real.dist_eq] using potential_difference_bound epsilon r c f hf hf1 y x

end KWKernelL8Holder
