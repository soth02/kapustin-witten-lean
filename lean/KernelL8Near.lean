import KernelLocalAnnulus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The actual four-dimensional near potential gains a radius power 1/2
from an L8 source. The factor 2 is the side length of the original sup-norm ball. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelL8Near
open KWTargetPerturbation KWDiracKernel KWKernelLocal MeasureTheory Set Metric Real

def nearConstant : ℝ := localL65Constant * (2:ℝ)^(1/6:ℝ)

theorem near_constant_nonneg : 0 ≤ nearConstant := by
  unfold nearConstant localL65Constant
  positivity

theorem restrict_L8_L6 (x : Point) (R : ℝ) (hR : 0 < R)
    (f : Point → ℝ) (hf : MemLp f 8) :
    MemLp ((ball x R).indicator f) 6 ∧
    (eLpNorm ((ball x R).indicator f) 6 volume).toReal ≤
      (2*R)^(1/6:ℝ) * (eLpNorm f 8 volume).toReal := by
  let μ := volume.restrict (ball x R)
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using measure_ball_lt_top (x := x) (r := R)⟩
  have hf8 : MemLp f 8 μ := hf.mono_measure Measure.restrict_le_self
  have hf6 : MemLp f 6 μ := hf8.mono_exponent (by norm_num)
  refine ⟨(memLp_indicator_iff_restrict measurableSet_ball).mpr hf6, ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball]
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (6:ENNReal) ≤ 8) hf8.1
  have ht : eLpNorm f 8 μ * μ univ ^ (1/(6:ENNReal).toReal-1/(8:ENNReal).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hf8.2.ne (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hh := ENNReal.toReal_mono ht hb
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hh
  norm_num at hh
  have hm : (μ univ).toReal = (2*R)^4 := by
    simpa [μ] using ball_volume_real x R hR
  rw [hm] at hh
  have hp : ((2*R)^4:ℝ)^(1/24:ℝ) = (2*R)^(1/6:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 2*R)]
    norm_num
  rw [hp] at hh
  calc
    _ ≤ (eLpNorm f 8 μ).toReal * (2*R)^(1/6:ℝ) := hh
    _ ≤ (eLpNorm f 8 volume).toReal * (2*R)^(1/6:ℝ) :=
      mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hf.2.ne
        (eLpNorm_mono_measure f Measure.restrict_le_self)) (by positivity)
    _ = _ := mul_comm _ _

theorem near_pairing (R epsilon : ℝ) (hR : 0 < R) (r c : Fin 8)
    (x : Point) (f : Point → ℝ) (hf : MemLp f 8) :
    IntegrableOn (fun y => |kernel epsilon (x-y) r c| * |f y|) (ball x R) ∧
    (∫ y in ball x R, |kernel epsilon (x-y) r c| * |f y|) ≤
      nearConstant * R^(1/2:ℝ) * (eLpNorm f 8 volume).toReal := by
  have hg := restrict_L8_L6 x R hR f hf
  have hw : ∀ y, (ball x R).indicator f y ≠ 0 → ‖x-y‖ < R := by
    intro y hy
    have hm : y ∈ ball x R := by
      by_contra hh
      exact hy (indicator_of_not_mem hh f)
    simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hm
  have hp := actual_local_pairing R epsilon hR.le r c x _ hg.1 hw
  have he : (fun y => |kernel epsilon (x-y) r c| * |(ball x R).indicator f y|) =
      (ball x R).indicator (fun y => |kernel epsilon (x-y) r c| * |f y|) := by
    funext y
    by_cases hy : y ∈ ball x R <;> simp [hy]
  rw [he] at hp
  refine ⟨(integrable_indicator_iff measurableSet_ball).mp hp.1, ?_⟩
  rw [integral_indicator measurableSet_ball] at hp
  calc
    _ ≤ localL65Constant * R^(1/3:ℝ) * (eLpNorm ((ball x R).indicator f) 6 volume).toReal := hp.2
    _ ≤ localL65Constant * R^(1/3:ℝ) * ((2*R)^(1/6:ℝ) * (eLpNorm f 8 volume).toReal) :=
      mul_le_mul_of_nonneg_left hg.2 (by unfold localL65Constant; positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le]
      have hh : R^(1/3:ℝ)*R^(1/6:ℝ)=R^(1/2:ℝ) := by
        rw [← Real.rpow_add hR]; norm_num
      unfold nearConstant
      calc
        _ = localL65Constant * (2:ℝ)^(1/6:ℝ) * (R^(1/3:ℝ)*R^(1/6:ℝ)) *
          (eLpNorm f 8 volume).toReal := by ring
        _ = _ := by rw [hh]

end KWKernelL8Near
