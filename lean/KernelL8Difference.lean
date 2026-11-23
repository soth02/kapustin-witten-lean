import KernelL8TailPairing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWKernelL8Difference
open KWTargetPerturbation KWDiracKernel KWKernelL8Tail KWKernelDifferencePointwise
open MeasureTheory Set Metric Real

def farConstant : ℝ := 1088*tailMass^(7/8 : ℝ)

theorem far_constant_nonneg : 0≤farConstant := by exact mul_nonneg (by norm_num) (Real.rpow_nonneg tail_mass_nonneg _)

def farRegion (x x' : Point) : Set Point := {y | 2*‖x-x'‖≤‖x-y‖}

theorem far_region_measurable (x x' : Point) : MeasurableSet (farRegion x x') :=
  measurableSet_le measurable_const (measurable_const.sub measurable_id).norm

theorem far_pointwise (epsilon : ℝ) (x x' : Point) (hne : x≠x') (r c : Fin 8)
    (y : Point) (hy : y∈farRegion x x') :
    |kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c|≤
      1088*‖x-x'‖*farWeight (2*‖x-x'‖) (x-y) := by
  have hh : 0<‖x-x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hy' : 2*‖x-x'‖≤‖x-y‖ := hy
  have hn : x-y≠0 := norm_pos_iff.mp (by linarith)
  have hd : ‖(x-y)-(x'-y)‖=‖x-x'‖ := by congr 1; abel
  have he := far_kernel_difference epsilon (x-y) (x'-y) hn (by rw [hd]; linarith) r c
  rw [hd] at he
  rw [farWeight,indicator_of_mem (show x-y∈{z : Point | 2*‖x-x'‖≤‖z‖} from hy')]
  nlinarith

theorem far_difference_pairing (epsilon : ℝ) (x x' : Point) (hne : x≠x')
    (r c : Fin 8) (f : Point→ℝ) (hf : MemLp f 8) :
    IntegrableOn (fun y=>|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|)
      (farRegion x x') ∧
    (∫y in farRegion x x',|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|)≤
      farConstant*‖x-x'‖^(1/2 : ℝ)*(eLpNorm f 8 volume).toReal := by
  let h : ℝ := ‖x-x'‖
  have hh : 0<h := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp := far_pairing (2*h) (by positivity) x f hf
  let g : Point→ℝ := fun y=>|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|
  have hg : AEStronglyMeasurable g volume :=
    (((KWKernelCompactLimit.kernel_measurable epsilon r c).comp
      (measurable_const.sub measurable_id)).sub
      ((KWKernelCompactLimit.kernel_measurable epsilon r c).comp
        (measurable_const.sub measurable_id))).norm.aestronglyMeasurable.mul hf.1.norm
  have hb : ∀y,(farRegion x x').indicator g y≤1088*h*(farWeight (2*h) (x-y)*|f y|) := by
    intro y
    by_cases hy : y∈farRegion x x'
    · rw [indicator_of_mem hy]
      exact (mul_le_mul_of_nonneg_right (far_pointwise epsilon x x' hne r c y hy)
        (abs_nonneg (f y))).trans_eq (by dsimp [g,h]; ring)
    · rw [indicator_of_not_mem hy]
      exact mul_nonneg (by positivity) (mul_nonneg (far_nonneg _ _) (abs_nonneg _))
  have hi : Integrable ((farRegion x x').indicator g) := by
    apply (hp.1.const_mul (1088*h)).mono' (hg.indicator (far_region_measurable x x'))
    filter_upwards [] with y
    have hgn : 0≤(farRegion x x').indicator g y := indicator_nonneg (fun y _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)) y
    simpa only [Real.norm_eq_abs,abs_of_nonneg hgn] using hb y
  have hpow : h*(2*h)^(-1/2 : ℝ)≤h^(1/2 : ℝ) := by
    calc
      _ ≤ h*h^(-1/2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hh (by linarith) (by norm_num)) hh.le
      _ = _ := by
        nth_rw 1 [←Real.rpow_one h]
        rw [←Real.rpow_add hh]
        norm_num
  refine ⟨(integrable_indicator_iff (far_region_measurable x x')).mp hi,?_⟩
  rw [←integral_indicator (far_region_measurable x x')]
  calc
    _ ≤ ∫y : Point,1088*h*(farWeight (2*h) (x-y)*|f y|) :=
      integral_mono_ae hi (hp.1.const_mul _) (Filter.Eventually.of_forall hb)
    _ = 1088*h*(∫y : Point,farWeight (2*h) (x-y)*|f y|) := integral_const_mul _ _
    _ ≤ 1088*h*((2*h)^(-1/2 : ℝ)*tailMass^(7/8 : ℝ)*(eLpNorm f 8 volume).toReal) :=
      mul_le_mul_of_nonneg_left hp.2 (by positivity)
    _ = 1088*(h*(2*h)^(-1/2 : ℝ))*tailMass^(7/8 : ℝ)*(eLpNorm f 8 volume).toReal := by ring
    _ ≤ 1088*h^(1/2 : ℝ)*tailMass^(7/8 : ℝ)*(eLpNorm f 8 volume).toReal := by
      gcongr
      exact Real.rpow_nonneg tail_mass_nonneg _
    _ = _ := by dsimp [farConstant,h]; ring

end KWKernelL8Difference


