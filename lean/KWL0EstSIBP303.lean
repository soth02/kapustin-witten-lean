import KWL0EstPolar301
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory
open Filter Topology
open scoped RealInnerProductSpace
namespace KWL0EstSIBP
abbrev Sp := EuclideanSpace ℝ (Fin 3)
noncomputable def gamma (x : Sp) (e : ℝ) (y : Sp) : ℝ :=
  1 / (4 * Real.pi * Real.sqrt (‖x - y‖ ^ 2 + e ^ 2))
noncomputable def gammaD (x : Sp) (e : ℝ) (y : Sp) : Sp →L[ℝ] ℝ :=
  (4 * Real.pi * Real.sqrt (‖x - y‖ ^ 2 + e ^ 2) ^ 3)⁻¹ • innerSL ℝ (x - y)
lemma radicand_pos (x y : Sp) {e : ℝ} (he : 0 < e) :
    0 < ‖x - y‖ ^ 2 + e ^ 2 := by positivity
lemma gamma_contDiff (x : Sp) {e : ℝ} (he : 0 < e) :
    ContDiff ℝ ⊤ (gamma x e) := by
  have ht : ContDiff ℝ ⊤ (fun y : Sp => x - y) := contDiff_const.sub contDiff_id
  have h : ContDiff ℝ ⊤ (fun y : Sp => ‖x - y‖ ^ 2 + e ^ 2) :=
    (ht.norm_sq ℝ).add contDiff_const
  have hs := h.sqrt (fun y => ne_of_gt (radicand_pos x y he))
  have hi := hs.inv (fun y => ne_of_gt (Real.sqrt_pos.2 (radicand_pos x y he)))
  convert (contDiff_const (c := (4 * Real.pi)⁻¹)).mul hi using 1
  ext y; simp only [gamma]; field_simp
lemma gamma_hasFDerivAt (x y : Sp) {e : ℝ} (he : 0 < e) :
    HasFDerivAt (gamma x e) (gammaD x e y) y := by
  have ht : HasFDerivAt (fun z : Sp => x - z) (-ContinuousLinearMap.id ℝ Sp) y := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have hs := (ht.norm_sq.add_const
    (e ^ 2)).sqrt (ne_of_gt (radicand_pos x y he))
  have hi := ((hasDerivAt_inv (ne_of_gt (Real.sqrt_pos.2 (radicand_pos x y he)))).comp_hasFDerivAt y hs).const_mul (4 * Real.pi)⁻¹
  convert hi using 1
  · ext z; simp only [gamma]; field_simp
  · ext v
    simp only [gammaD, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply, innerSL_apply, smul_eq_mul, inner_neg_right]
    rw [pow_succ, Real.sq_sqrt (le_of_lt (radicand_pos x y he))]
    field_simp
    ring
lemma gamma_fderiv_axis (x y : Sp) {e : ℝ} (he : 0 < e) (k : Fin 3) :
    fderiv ℝ (gamma x e) y (EuclideanSpace.single k 1) =
      (x - y) k / (4 * Real.pi * Real.sqrt (‖x - y‖ ^ 2 + e ^ 2) ^ 3) := by
  rw [(gamma_hasFDerivAt x y he).fderiv]
  simp [gammaD, EuclideanSpace.inner_single_right, div_eq_mul_inv, mul_comm]
lemma weighted_integrable (g : Sp → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Sp) :
    Integrable (fun y => g y * ‖x-y‖⁻¹) ∧
      Integrable (fun y => g y * (‖x-y‖ ^ 2)⁻¹) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball x
  apply KWL0EstPolar.P4 x R M g hg.aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using hM
  · intro y hy
    by_contra hn
    have hm := hR (subset_tsupport g (Function.mem_support.mpr hn))
    exact (not_lt_of_ge hy) (by simpa only [Metric.mem_ball, dist_eq_norm] using hm)
lemma regularized_ibp (psi : Sp → ℝ) (hp : ContDiff ℝ 1 psi)
    (hc : HasCompactSupport psi) (x : Sp) {e : ℝ} (he : 0 < e) (k : Fin 3) :
    (∫ y, gamma x e y * fderiv ℝ psi y (EuclideanSpace.single k 1)) =
      -(∫ y, (x-y) k * psi y /
        (4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3)) := by
  let v : Sp := EuclideanSpace.single k 1
  have hg := gamma_contDiff x he
  have hgc : Continuous (gamma x e) := hg.continuous
  have hdgc : Continuous (fun y => fderiv ℝ (gamma x e) y v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdpc : Continuous (fun y => fderiv ℝ psi y v) :=
    (hp.continuous_fderiv le_rfl).clm_apply continuous_const
  have hdg := (hdgc.mul hp.continuous).integrable_of_hasCompactSupport (μ := volume) hc.mul_left
  have hgp := (hgc.mul hdpc).integrable_of_hasCompactSupport (μ := volume)
    (hc.fderiv_apply ℝ v).mul_left
  have hprod := (hgc.mul hp.continuous).integrable_of_hasCompactSupport (μ := volume) hc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hdg hgp hprod (hg.differentiable (by simp)) (hp.differentiable le_rfl)
  convert h using 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only [v]
    rw [gamma_fderiv_axis x y he k]
    ring)
lemma sqrt_ge_radius (x y : Sp) (e : ℝ) :
    ‖x-y‖ ≤ Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) := by
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e) :
    ‖x-y‖ ^ 2 ≤ ‖x-y‖ ^ 2 + e ^ 2)
  simpa only [Real.sqrt_sq_eq_abs, abs_norm] using h
lemma gamma_bound (x y : Sp) (e : ℝ) (hne : y ≠ x) :
    |gamma x e y| ≤ 1 / (4 * Real.pi * ‖x-y‖) := by
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hq := sqrt_ge_radius x y e
  have hq0 : 0 < Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) := hr.trans_le hq
  rw [abs_of_pos (show 0 < gamma x e y by unfold gamma; positivity)]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left hq (by positivity))
lemma gradient_bound (x y : Sp) (e : ℝ) (hne : y ≠ x) (k : Fin 3) :
    |(x-y) k / (4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3)| ≤
      1 / (4 * Real.pi * ‖x-y‖ ^ 2) := by
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hq := sqrt_ge_radius x y e
  have hq0 : 0 < Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) := hr.trans_le hq
  have hc : |(x-y) k| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) k
  rw [abs_div, abs_of_pos (show 0 < 4 * Real.pi *
    Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3 by positivity)]
  calc
    _ ≤ ‖x-y‖ / (4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ ≤ ‖x-y‖ / (4 * Real.pi * ‖x-y‖ ^ 3) :=
      div_le_div_of_nonneg_left hr.le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hq 3) (by positivity))
    _ = _ := by field_simp; ring
lemma ae_away (x : Sp) : ∀ᵐ y : Sp, y ≠ x := by
  simpa only [Set.mem_singleton_iff] using
    (Set.countable_singleton x).ae_not_mem (volume : Measure Sp)
lemma dominators_integrable (g : Sp → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Sp) :
    Integrable (fun y => |g y| / (4 * Real.pi * ‖x-y‖)) ∧
      Integrable (fun y => |g y| / (4 * Real.pi * ‖x-y‖ ^ 2)) := by
  have h := weighted_integrable (fun y => |g y|) hg.abs hc.abs x
  constructor
  · convert h.1.const_mul (4 * Real.pi)⁻¹ using 1
    ext y; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · convert h.2.const_mul (4 * Real.pi)⁻¹ using 1
    ext y; simp only [div_eq_mul_inv, mul_inv_rev]; ring
lemma left_integrable (g : Sp → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Sp) : Integrable (fun y => g y / (4 * Real.pi * ‖x-y‖)) := by
  convert (weighted_integrable g hg hc x).1.const_mul (4 * Real.pi)⁻¹ using 1
  ext y; simp only [div_eq_mul_inv, mul_inv_rev]; ring
lemma right_integrable (g : Sp → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Sp) (k : Fin 3) :
    Integrable (fun y => (x-y) k * g y / (4 * Real.pi * ‖x-y‖ ^ 3)) := by
  have hm : Measurable (fun y : Sp => (x-y) k) :=
    ((EuclideanSpace.proj k).continuous.comp (continuous_const.sub continuous_id)).measurable
  apply (dominators_integrable g hg hc x).2.mono'
    ((hm.mul hg.measurable).div (measurable_const.mul
      ((measurable_const.sub measurable_id).norm.pow_const 3))).aestronglyMeasurable
  filter_upwards [ae_away x] with y hy
  have h := gradient_bound x y 0 hy k
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm] at h
  calc
    ‖(x-y) k * g y / (4 * Real.pi * ‖x-y‖ ^ 3)‖ =
        |(x-y) k / (4 * Real.pi * ‖x-y‖ ^ 3)| * |g y| := by
      rw [Real.norm_eq_abs]; simp only [abs_div, abs_mul]; ring
    _ ≤ (1 / (4 * Real.pi * ‖x-y‖ ^ 2)) * |g y| :=
      mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := by ring
lemma weighted_limits (g : Sp → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (x : Sp) (k : Fin 3) :
    Tendsto (fun e : ℝ => ∫ y, gamma x e y * g y) (𝓝[>] 0)
      (𝓝 (∫ y, g y / (4 * Real.pi * ‖x-y‖))) ∧
    Tendsto (fun e : ℝ => ∫ y, (x-y) k * g y /
      (4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3)) (𝓝[>] 0)
      (𝓝 (∫ y, (x-y) k * g y / (4 * Real.pi * ‖x-y‖ ^ 3))) := by
  have hdom := dominators_integrable g hg hc x
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => |g y| / (4 * Real.pi * ‖x-y‖))
    · filter_upwards [he] with e he
      exact ((gamma_contDiff x he).continuous.mul hg).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun e => by
        filter_upwards [ae_away x] with y hy
        calc
          ‖gamma x e y * g y‖ = |gamma x e y| * |g y| := by
            simp only [Real.norm_eq_abs, abs_mul]
          _ ≤ (1 / (4 * Real.pi * ‖x-y‖)) * |g y| :=
            mul_le_mul_of_nonneg_right (gamma_bound x y e hy) (abs_nonneg _)
          _ = _ := by ring)
    · exact hdom.1
    · filter_upwards [ae_away x] with y hy
      have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      have hs : ContinuousAt (fun e : ℝ => Real.sqrt (‖x-y‖ ^ 2 + e ^ 2)) 0 :=
        (continuousAt_const.add (continuousAt_id.pow 2)).sqrt
      have hd : 4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
        simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm]
        positivity
      have ht : ContinuousAt (fun e : ℝ => (1 / (4 * Real.pi *
          Real.sqrt (‖x-y‖ ^ 2 + e ^ 2))) * g y) 0 :=
        (continuousAt_const.div (continuousAt_const.mul hs) hd).mul continuousAt_const
      convert ht.tendsto.mono_left nhdsWithin_le_nhds using 1
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm]
      congr 1; ring
  · apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => |g y| / (4 * Real.pi * ‖x-y‖ ^ 2))
    · have hm : Measurable (fun y : Sp => (x-y) k) :=
        ((EuclideanSpace.proj k).continuous.comp (continuous_const.sub continuous_id)).measurable
      exact Filter.Eventually.of_forall (fun e =>
        ((hm.mul hg.measurable).div (measurable_const.mul
          ((((measurable_const.sub measurable_id).norm.pow_const 2).add
            measurable_const).sqrt.pow_const 3))).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun e => by
        filter_upwards [ae_away x] with y hy
        calc
          ‖(x-y) k * g y / (4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3)‖ =
              |(x-y) k / (4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3)| * |g y| := by
            rw [Real.norm_eq_abs]; simp only [abs_div, abs_mul]; ring
          _ ≤ (1 / (4 * Real.pi * ‖x-y‖ ^ 2)) * |g y| :=
            mul_le_mul_of_nonneg_right (gradient_bound x y e hy k) (abs_nonneg _)
          _ = _ := by ring)
    · exact hdom.2
    · filter_upwards [ae_away x] with y hy
      have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      have hs : ContinuousAt (fun e : ℝ => Real.sqrt (‖x-y‖ ^ 2 + e ^ 2)) 0 :=
        (continuousAt_const.add (continuousAt_id.pow 2)).sqrt
      have hd : 4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + (0 : ℝ) ^ 2) ^ 3 ≠ 0 := by
        simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm]
        positivity
      have ht : ContinuousAt (fun e : ℝ => (x-y) k * g y /
          (4 * Real.pi * Real.sqrt (‖x-y‖ ^ 2 + e ^ 2) ^ 3)) 0 :=
        continuousAt_const.div (continuousAt_const.mul (hs.pow 3)) hd
      convert ht.tendsto.mono_left nhdsWithin_le_nhds using 1
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm]
theorem sibp (psi : Sp → ℝ) (hp : ContDiff ℝ 1 psi) (hc : HasCompactSupport psi)
    (x : Sp) (k : Fin 3) :
    Integrable (fun y => fderiv ℝ psi y (EuclideanSpace.single k 1) /
      (4 * Real.pi * ‖x-y‖)) ∧
    Integrable (fun y => (x-y) k * psi y / (4 * Real.pi * ‖x-y‖ ^ 3)) ∧
    (∫ y, fderiv ℝ psi y (EuclideanSpace.single k 1) / (4 * Real.pi * ‖x-y‖)) =
      -(∫ y, (x-y) k * psi y / (4 * Real.pi * ‖x-y‖ ^ 3)) := by
  have hd : Continuous (fun y => fderiv ℝ psi y (EuclideanSpace.single k 1)) :=
    (hp.continuous_fderiv le_rfl).clm_apply continuous_const
  have hdc := hc.fderiv_apply ℝ (EuclideanSpace.single k 1)
  refine ⟨left_integrable _ hd hdc x, right_integrable psi hp.continuous hc x k, ?_⟩
  have hL := (weighted_limits _ hd hdc x k).1
  have hR := ((weighted_limits psi hp.continuous hc x k).2).neg
  apply tendsto_nhds_unique hL
  apply hR.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (regularized_ibp psi hp hc x he k).symm
end KWL0EstSIBP
