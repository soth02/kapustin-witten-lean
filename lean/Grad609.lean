import Potential459
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace KWHGrad609
open KWP7Ball459

/-- 578 S5 algebra (602 L18/L19 input): with r = 1 - h the shell/ball ratio is c(h). -/
theorem s5_ratio (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ((1 - h + h) ^ 3 - (1 - h) ^ 3) / (h * (1 - h) ^ 3) = (3 - 3 * h + h ^ 2) / (1 - h) ^ 3 := by
  have h2 : (1 - h) ≠ 0 := by linarith
  field_simp
  ring

/-- 602 L19: c(h) -> 3 as h decreases to 0 (the step that produces the constant 3). -/
theorem l19_limit :
    Tendsto (fun h : ℝ => (3 - 3 * h + h ^ 2) / (1 - h) ^ 3) (𝓝[>] 0) (𝓝 3) := by
  have hn : Tendsto (fun h : ℝ => 3 - 3 * h + h ^ 2) (𝓝 0) (𝓝 (3 - 3 * 0 + 0 ^ 2)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_id.pow 2)).tendsto 0
  have hd : Tendsto (fun h : ℝ => (1 - h) ^ 3) (𝓝 0) (𝓝 ((1 - 0) ^ 3)) :=
    ((continuous_const.sub continuous_id).pow 3).tendsto 0
  have h3 := hn.div hd (by norm_num)
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  convert h3 using 2
  norm_num

/-- 578 S3 / 602 crescent: points of B(h e, r) outside B(0, r) have inner(x, e) > h/2. -/
theorem s3_crescent (x e : Space) (h r : ℝ) (he : ‖e‖ = 1) (hh : 0 < h) (hr : 0 ≤ r)
    (hin : ‖x - h • e‖ < r) (hout : r ≤ ‖x‖) : h / 2 < (inner x e : ℝ) := by
  have hsq := @norm_sub_sq_real Space _ _ x (h • e)
  rw [real_inner_smul_right, norm_smul, he, Real.norm_eq_abs, abs_of_pos hh] at hsq
  have h1 : ‖x - h • e‖ ^ 2 < r ^ 2 := by
    have := norm_nonneg (x - h • e)
    nlinarith
  have h2 : r ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
  nlinarith

/-- 602 L23 / 578 S6: operator norm from a uniform unit-direction bound. -/
theorem opnorm_of_unit (L : Space →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ e : Space, ‖e‖ = 1 → |L e| ≤ C) : ‖L‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have he : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hb _ he
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h1
    rw [Real.norm_eq_abs]
    have h2 : |L z| = ‖z‖ * (‖z‖⁻¹ * |L z|) := by field_simp
    rw [h2, mul_comm C]
    exact mul_le_mul_of_nonneg_left h1 hn.le

/-- 602 L20-L22 / 578 S6: an eventual difference-quotient bound with limit C bounds L e. -/
theorem dir_bound (v : Space → ℝ) (hv : DifferentiableAt ℝ v 0) (e : Space)
    (K : ℝ → ℝ) (C : ℝ) (hK : Tendsto K (𝓝[>] 0) (𝓝 C))
    (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), |(v (h • e) - v 0) / h| ≤ K h) :
    |fderiv ℝ v 0 e| ≤ C := by
  have hc : HasDerivAt (fun h : ℝ => h • e) ((1 : ℝ) • e) 0 := (hasDerivAt_id 0).smul_const e
  have hcomp : HasDerivAt (fun h : ℝ => v (h • e)) (fderiv ℝ v 0 ((1 : ℝ) • e)) 0 := by
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hv.hasFDerivAt hc (by simp)
  rw [one_smul] at hcomp
  have hs := hcomp.tendsto_slope_zero_right
  have hs2 : Tendsto (fun h : ℝ => (v (h • e) - v 0) / h) (𝓝[>] 0) (𝓝 (fderiv ℝ v 0 e)) := by
    refine hs.congr' (Eventually.of_forall fun h => ?_)
    simp [div_eq_inv_mul]
  exact le_of_tendsto_of_tendsto hs2.abs hK hb

end KWHGrad609
