import KernelLocalPairing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The annular cutoff estimate uses only the actual kernel size, finite
four-dimensional volume and Holder4/3·4, with no global potential estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelLocal
open KWTargetPerturbation KWDiracKernel KWKernelPointwise KWKernelCompactLimit
open MeasureTheory Set Metric Real Filter

theorem ball_volume_real (x : Point) (R : ℝ) (hR : 0 < R) :
    (volume (ball x R)).toReal = (2*R)^4 := by
  rw [ball_pi x hR]
  simp only [Real.ball_eq_Ioo]
  rw [volume_pi_Ioo_toReal (fun i => by dsimp; linarith)]
  have he (i : Fin 4) : x i+R-(x i-R)=2*R := by ring
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem conjugate_four : (4/3 : ℝ).HolderConjugate 4 := by
  rw [Real.holderConjugate_iff]
  norm_num

theorem four_norm_identity (f : Point → ℝ) (hf : MemLp f 4) :
    (∫ y : Point, |f y| ^ (4 : ℝ)) ^ (1/4 : ℝ) = (eLpNorm f 4 volume).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal]
  · norm_num [Real.norm_eq_abs]
  · exact Real.rpow_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)) _

theorem ball_pairing_L4 (x : Point) (R : ℝ) (hR : 0 < R)
    (f : Point → ℝ) (hf : MemLp f 4) :
    Integrable (fun y : Point => (ball x R).indicator (fun _ => (1:ℝ)) y * |f y|) ∧
    (∫ y : Point, (ball x R).indicator (fun _ => (1:ℝ)) y * |f y|) ≤
      8*R^3*(eLpNorm f 4 volume).toReal := by
  let g : Point → ℝ := (ball x R).indicator (fun _ => 1)
  have hg : MemLp g (ENNReal.ofReal (4/3 : ℝ)) :=
    memLp_indicator_const _ measurableSet_ball 1 (Or.inr (measure_ball_lt_top).ne)
  have hff : MemLp f (ENNReal.ofReal (4 : ℝ)) := by simpa using hf
  letI := conjugate_four.ennrealOfReal
  have hi := hg.integrable_mul hff.norm
  have he : ∀ y, ‖g y‖ = g y := fun y => Real.norm_of_nonneg
    (indicator_nonneg (fun _ _ => by norm_num) y)
  have hp : (fun y => g y ^ (4/3 : ℝ)) = g := by
    funext y
    by_cases hy : y ∈ ball x R <;> simp [g, hy]
  have hm : ∫ y : Point, g y = (2*R)^4 := by
    rw [integral_indicator_const 1 measurableSet_ball]
    simp only [smul_eq_mul, mul_one, measureReal_def]
    exact ball_volume_real x R hR
  have hh := integral_mul_norm_le_Lp_mul_Lq conjugate_four hg hff
  simp only [he, Real.norm_eq_abs] at hh
  rw [hp, hm] at hh
  have hpow : (((2*R)^4 : ℝ)) ^ (3/4 : ℝ) = 8*R^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 2*R)]
    calc
      _ = (2*R) ^ ((3:ℕ):ℝ) := by congr 1; norm_num
      _ = (2*R) ^ (3:ℕ) := Real.rpow_natCast _ _
      _ = _ := by ring
  norm_num only [one_div, inv_div, inv_one] at hh
  rw [hpow, four_norm_identity f hf] at hh
  exact ⟨hi, hh⟩

theorem annular_kernel_pointwise (R epsilon : ℝ) (hR : 0 < R)
    (r c : Fin 8) (z : Point) (hz : R/4 ≤ ‖z‖) :
    |kernel epsilon z r c| ≤ 256 / R^3 := by
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  calc
    _ ≤ 4*‖z‖^(-3:ℝ) := kernel_bound epsilon z (norm_pos_iff.mp hn) r c
    _ ≤ 4*(R/4)^(-3:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hz (by norm_num)) (by norm_num)
    _ = _ := by
      rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ R/4)]
      change 4 * ((R/4) ^ ((3:ℕ):ℝ))⁻¹ = 256 / R^3
      rw [Real.rpow_natCast]
      field_simp
      ring

theorem actual_annular_pairing (R epsilon : ℝ) (hR : 0 < R)
    (r c : Fin 8) (x : Point) (f : Point → ℝ) (hf : MemLp f 4)
    (hw : ∀ y, f y ≠ 0 → R/4 ≤ ‖x-y‖ ∧ ‖x-y‖ < R) :
    Integrable (fun y : Point => |kernel epsilon (x-y) r c| * |f y|) ∧
    (∫ y : Point, |kernel epsilon (x-y) r c| * |f y|) ≤
      2048 * (eLpNorm f 4 volume).toReal := by
  let g : Point → ℝ := fun y => (ball x R).indicator (fun _ => (1:ℝ)) y * |f y|
  have hb := ball_pairing_L4 x R hR f hf
  have hnon : ∀ y, 0 ≤ g y := fun y => mul_nonneg
    (indicator_nonneg (fun _ _ => by norm_num) y) (abs_nonneg _)
  have hbound : ∀ y, |kernel epsilon (x-y) r c| * |f y| ≤ (256/R^3)*g y := by
    intro y
    by_cases hy : f y = 0
    · simp [g, hy]
    · have hh := hw y hy
      have hyb : y ∈ ball x R := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hh.2
      dsimp [g]
      rw [indicator_of_mem hyb, one_mul]
      exact mul_le_mul_of_nonneg_right (annular_kernel_pointwise R epsilon hR r c (x-y) hh.1)
        (abs_nonneg _)
  have hi : Integrable (fun y : Point => |kernel epsilon (x-y) r c| * |f y|) := by
    apply (hb.1.const_mul (256/R^3)).mono'
    · exact ((KWKernelCompactLimit.kernel_measurable epsilon r c).comp
        (measurable_const.sub measurable_id)).norm.aestronglyMeasurable.mul hf.1.norm
    · filter_upwards [] with y
      simpa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))] using hbound y
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y : Point, (256/R^3)*g y := integral_mono_ae hi (hb.1.const_mul _)
      (Eventually.of_forall hbound)
    _ = (256/R^3)*∫ y : Point, g y := integral_const_mul _ _
    _ ≤ (256/R^3)*(8*R^3*(eLpNorm f 4 volume).toReal) :=
      mul_le_mul_of_nonneg_left hb.2 (by positivity)
    _ = _ := by field_simp; ring

end KWKernelLocal
