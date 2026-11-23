import KernelL8Difference
import KernelL8Near

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWKernelL8Difference
open KWTargetPerturbation KWDiracKernel KWKernelL8Near
open MeasureTheory Set Metric Real

def nearDifferenceConstant : ℝ := nearConstant*((2:ℝ)^(1/2:ℝ)+(3:ℝ)^(1/2:ℝ))

theorem near_difference_constant_nonneg : 0≤nearDifferenceConstant :=
  mul_nonneg near_constant_nonneg (add_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))

theorem near_difference_pairing (epsilon : ℝ) (x x' : Point) (hne : x≠x')
    (r c : Fin 8) (f : Point→ℝ) (hf : MemLp f 8) :
    IntegrableOn (fun y=>|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|)
      (ball x (2*‖x-x'‖)) ∧
    (∫y in ball x (2*‖x-x'‖),|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|)≤
      nearDifferenceConstant*‖x-x'‖^(1/2 : ℝ)*(eLpNorm f 8 volume).toReal := by
  let h : ℝ := ‖x-x'‖
  have hh : 0<h := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hx := near_pairing (2*h) epsilon (by positivity) r c x f hf
  have hx' := near_pairing (3*h) epsilon (by positivity) r c x' f hf
  have hs : ball x (2*h)⊆ball x' (3*h) := by
    intro y hy
    have hy' : ‖x-y‖<2*h := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    have ht : ‖x'-y‖≤h+‖x-y‖ := by
      calc
        _ = ‖(x'-x)+(x-y)‖ := by congr 1; abel
        _ ≤ ‖x'-x‖+‖x-y‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    have hl : ‖x'-y‖<3*h := by linarith
    simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hl
  let g : Point→ℝ := fun y=>|kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c| * |f y|
  have hg : AEStronglyMeasurable g (volume.restrict (ball x (2*h))) :=
    (((KWKernelCompactLimit.kernel_measurable epsilon r c).comp
      (measurable_const.sub measurable_id)).sub
      ((KWKernelCompactLimit.kernel_measurable epsilon r c).comp
        (measurable_const.sub measurable_id))).norm.aestronglyMeasurable.mul
          (hf.1.mono_measure Measure.restrict_le_self).norm
  have hb (y : Point) : g y≤|kernel epsilon (x-y) r c| * |f y|+
      |kernel epsilon (x'-y) r c| * |f y| := by
    have ht := mul_le_mul_of_nonneg_right (abs_sub (kernel epsilon (x-y) r c)
      (kernel epsilon (x'-y) r c)) (abs_nonneg (f y))
    simpa only [add_mul] using ht
  have hyi := hx'.1.mono_set hs
  have hi : IntegrableOn g (ball x (2*h)) := by
    apply (hx.1.add hyi).mono' hg
    filter_upwards [] with y
    have hn : 0≤g y := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hn] using hb y
  have hmono : (∫y in ball x (2*h),|kernel epsilon (x'-y) r c| * |f y|)≤
      ∫y in ball x' (3*h),|kernel epsilon (x'-y) r c| * |f y| :=
    setIntegral_mono_set hx'.1 (Filter.Eventually.of_forall (fun y=>mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      (Filter.Eventually.of_forall hs)
  have hp (a : ℝ) (ha : 0≤a) : (a*h)^(1/2:ℝ)=a^(1/2:ℝ)*h^(1/2:ℝ) := Real.mul_rpow ha hh.le
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫y in ball x (2*h),(|kernel epsilon (x-y) r c| * |f y|+
        |kernel epsilon (x'-y) r c| * |f y|) :=
      integral_mono_ae hi (hx.1.add hyi) (Filter.Eventually.of_forall hb)
    _ = (∫y in ball x (2*h),|kernel epsilon (x-y) r c| * |f y|)+
        (∫y in ball x (2*h),|kernel epsilon (x'-y) r c| * |f y|) := integral_add hx.1 hyi
    _ ≤ nearConstant*(2*h)^(1/2:ℝ)*(eLpNorm f 8 volume).toReal+
        nearConstant*(3*h)^(1/2:ℝ)*(eLpNorm f 8 volume).toReal := add_le_add hx.2 (hmono.trans hx'.2)
    _ = _ := by rw [hp 2 (by norm_num),hp 3 (by norm_num)]; dsimp [nearDifferenceConstant,h]; ring

theorem near_complement (x x' : Point) :
    (ball x (2*‖x-x'‖))ᶜ=farRegion x x' := by
  ext y
  simp [farRegion,mem_ball,dist_eq_norm,norm_sub_rev,not_lt]

end KWKernelL8Difference

