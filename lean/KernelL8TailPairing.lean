import KernelL8Tail

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWKernelL8Tail
open KWTargetPerturbation MeasureTheory Set Real

def farWeight (R : ℝ) (z : Point) : ℝ :=
  {z : Point | R≤‖z‖}.indicator (fun z=>‖z‖^(-4 : ℝ)) z

theorem far_nonneg (R : ℝ) (z : Point) : 0≤farWeight R z :=
  indicator_nonneg (fun z _=>Real.rpow_nonneg (norm_nonneg z) _) z

theorem far_measurable (R : ℝ) : Measurable (farWeight R) :=
  (measurable_norm.pow_const _).indicator (measurableSet_le measurable_const measurable_norm)

theorem far_power (R : ℝ) (z : Point) :
    (farWeight R z)^(8/7 : ℝ)=tailWeight R z := by
  by_cases hz : R≤‖z‖
  · simp only [farWeight,tailWeight,indicator_of_mem (show z∈{z : Point | R≤‖z‖} from hz)]
    rw [←Real.rpow_mul (norm_nonneg z)]
    norm_num
  · simp [farWeight,tailWeight,hz,Real.zero_rpow (by norm_num : (8/7:ℝ)≠0)]

theorem far_memLp (R : ℝ) (hR : 0<R) (x : Point) :
    MemLp (fun y : Point=>farWeight R (x-y)) (ENNReal.ofReal (8/7 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun y : Point=>farWeight R (x-y)) volume :=
    ((far_measurable R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp
  have hi := (tail_integrable R hR).comp_sub_left x
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤8/7),
    Real.norm_of_nonneg (far_nonneg R _),far_power] using hi

theorem conjugate_eight : (8/7 : ℝ).HolderConjugate 8 := by
  rw [Real.holderConjugate_iff]
  norm_num

theorem eight_norm_identity (f : Point→ℝ) (hf : MemLp f 8) :
    (∫y : Point,|f y|^(8:ℝ))^(1/8:ℝ)=(eLpNorm f 8 volume).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),ENNReal.toReal_ofReal]
  · norm_num [Real.norm_eq_abs]
  · exact Real.rpow_nonneg (integral_nonneg (fun y=>Real.rpow_nonneg (norm_nonneg _) _)) _

theorem far_pairing (R : ℝ) (hR : 0<R) (x : Point) (f : Point→ℝ) (hf : MemLp f 8) :
    Integrable (fun y=>farWeight R (x-y)*|f y|) ∧
    (∫y : Point,farWeight R (x-y)*|f y|)≤
      R^(-1/2:ℝ)*tailMass^(7/8:ℝ)*(eLpNorm f 8 volume).toReal := by
  have hff : MemLp f (ENNReal.ofReal (8:ℝ)) := by simpa using hf
  letI := conjugate_eight.ennrealOfReal
  have hi := (far_memLp R hR x).integrable_mul hff.norm
  have hh := integral_mul_norm_le_Lp_mul_Lq conjugate_eight (far_memLp R hR x) hff
  simp only [Real.norm_of_nonneg (far_nonneg R _),Real.norm_eq_abs,far_power] at hh
  rw [integral_sub_left_eq_self,tail_integral R hR] at hh
  have hp : (R^(-4/7:ℝ)*tailMass)^(7/8:ℝ)=R^(-1/2:ℝ)*tailMass^(7/8:ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) tail_mass_nonneg,
      ←Real.rpow_mul hR.le]
    norm_num
  norm_num only [one_div,inv_div,inv_one] at hh
  simp only [neg_div] at hp
  rw [hp,eight_norm_identity f hf] at hh
  refine ⟨hi,?_⟩
  simpa only [neg_div] using hh

end KWKernelL8Tail


