import KernelL8Majorant
import Mathlib.MeasureTheory.Integral.Prod

/-! Literal singular potential of an L8 and L1 source on the original
four-dimensional coordinate space: existence, uniform bound and singular limit. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelL8Potential
open KWTargetPerturbation KWDiracKernel KWKernelL8Near KWKernelL8Majorant
open KWKernelPointwise KWKernelCompactLimit MeasureTheory Set Metric Real Filter
open scoped Topology

def potential (epsilon : ℝ) (r c : Fin 8) (f : Point → ℝ) (x : Point) : ℝ :=
  ∫ y, kernel epsilon (x-y) r c * f y

theorem potential_integrable (epsilon : ℝ) (r c : Fin 8) (f : Point → ℝ)
    (hf : MemLp f 8) (hf1 : Integrable f) (x : Point) :
    Integrable (fun y => kernel epsilon (x-y) r c * f y) :=
  (source_majorant_integrable x f hf hf1).mono'
    (((kernel_measurable epsilon r c).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.1)
    (source_majorant_bound x f epsilon r c)

theorem potential_aestronglyMeasurable (epsilon : ℝ) (r c : Fin 8)
    (f : Point → ℝ) (hf : MemLp f 8) : AEStronglyMeasurable (potential epsilon r c f) volume := by
  have hh : AEStronglyMeasurable
      (fun p : Point × Point => kernel epsilon (p.1-p.2) r c * f p.2) (volume.prod volume) :=
    (((kernel_measurable epsilon r c).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul hf.1.snd
  exact hh.integral_prod_right'

theorem potential_bound (epsilon : ℝ) (r c : Fin 8) (f : Point → ℝ)
    (hf : MemLp f 8) (hf1 : Integrable f) (x : Point) :
    |potential epsilon r c f x| ≤ nearConstant*(eLpNorm f 8 volume).toReal + 4*∫ y, |f y| := by
  have hi := (potential_integrable epsilon r c f hf hf1 x).norm
  have hi' : Integrable (fun y => |kernel epsilon (x-y) r c| * |f y|) := by
    simpa only [norm_mul, Real.norm_eq_abs] using hi
  have hn := near_pairing 1 epsilon (by norm_num) r c x f hf
  have hfar : (∫ y in (ball x 1)ᶜ, |kernel epsilon (x-y) r c| * |f y|) ≤ 4*∫ y, |f y| := by
    calc
      _ ≤ ∫ y in (ball x 1)ᶜ, 4*|f y| := by
        apply integral_mono_ae hi'.integrableOn (hf1.norm.const_mul 4).integrableOn
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hz : 1 ≤ ‖x-y‖ := by
          have hh : ¬ dist y x < 1 := hy
          simpa only [dist_eq_norm, norm_sub_rev] using le_of_not_gt hh
        have hn : x-y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz)
        have hk : |kernel epsilon (x-y) r c| ≤ 4 := by
          calc
            _ ≤ 4*‖x-y‖^(-3:ℝ) := kernel_bound epsilon _ hn r c
            _ ≤ 4*(1:ℝ)^(-3:ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by norm_num) hz (by norm_num)) (by norm_num)
            _ = 4 := by norm_num
        exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ ≤ ∫ y, 4*|f y| := integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall (fun y => by positivity)) (hf1.norm.const_mul 4)
      _ = _ := integral_const_mul _ _
  calc
    _ ≤ ∫ y, |kernel epsilon (x-y) r c| * |f y| := by
      simpa only [potential, Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun y => kernel epsilon (x-y) r c*f y)
    _ = (∫ y in ball x 1, |kernel epsilon (x-y) r c| * |f y|) +
        (∫ y in (ball x 1)ᶜ, |kernel epsilon (x-y) r c| * |f y|) :=
      (integral_add_compl measurableSet_ball hi').symm
    _ ≤ _ := add_le_add (by simpa using hn.2) hfar

theorem potential_limit (r c : Fin 8) (f : Point → ℝ)
    (hf : MemLp f 8) (hf1 : Integrable f) (x : Point) :
    Tendsto (fun epsilon : ℝ => potential epsilon r c f x) (𝓝 0)
      (𝓝 (potential 0 r c f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (sourceMajorant x f)
  · exact Eventually.of_forall (fun epsilon =>
      (potential_integrable epsilon r c f hf hf1 x).aestronglyMeasurable)
  · exact Eventually.of_forall (fun epsilon => source_majorant_bound x f epsilon r c)
  · exact source_majorant_integrable x f hf hf1
  · have ha : ∀ᵐ y : Point, y ≠ x := by rw [ae_iff]; simp
    filter_upwards [ha] with y hy
    exact (kernel_tendsto_zero (x-y) (sub_ne_zero.mpr (Ne.symm hy)) r c).mul tendsto_const_nhds

end KWKernelL8Potential
