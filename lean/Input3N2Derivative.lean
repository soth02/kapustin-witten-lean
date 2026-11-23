import Input3N2Geometry
import Input3N2Bands
import Input3PhysicalFrechet
import Input3SourceCollars
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Filter Set Metric KWTargetPerturbation Input3PhysicalKernel Input3Shell
open MWLitSmoothCutoffAdmissibility1197
open scoped Topology
set_option autoImplicit false
namespace Input3N2

private theorem finite_region (p : Point) (hp : 0 < p 3) (a b : ℝ) (hb : b ≤ 1/128) {C : Set ℝ} (hC : MeasurableSet C) :
    sourceMeasure (region p a b C) < ⊤ := by
  have hi := Input3SourceCollars.weighted_of_bound (fun _ : Point => (1:ℝ)) measurable_const (region_meas p a b hC)
    ((p 3/2)⁻¹) (by
      filter_upwards [ae_restrict_mem ((region_meas p a b hC).inter Input3SourceBand.cell_meas)] with q hq
      have ht : rT p q/p 3 ∈ Ioc a b := hq.1.1
      have hr := (div_le_iff₀ hp).mp (ht.2.trans hb)
      have hs := (le_abs_self (p 3-q 3)).trans (Input3NearVolume.height_le_radius p q)
      simpa only [norm_one,mul_one] using inv_anti₀ (half_pos hp) (by linarith : p 3/2 ≤ q 3))
  exact (integrableOn_const.mp hi).resolve_left one_ne_zero

/-- Differentiate the translated evaluation point on a fixed, genuinely punctured physical
domain. The bound used for differentiation may depend on the puncture; the final flux bound
is uniform in it. -/
theorem derivative_integral {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : p ∈ KWMW272.Slab) (j : Fin 3) {C : Set ℝ} (hC : MeasurableSet C)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/128) :
    HasDerivAt (fun t : ℝ => ∫ q in region p a b C, physical 0 (move j t p) q ∂sourceMeasure)
      ((p 3)⁻¹ • ∫ q in region p a b C, physical j.castSucc.succ p q ∂sourceMeasure) 0 := by
  let R := region p a b C
  let μ := sourceMeasure.restrict R
  have hy := hp.1
  haveI : IsFiniteMeasure μ := ⟨by change sourceMeasure.restrict R univ < ⊤; rw [Measure.restrict_apply_univ]; exact finite_region p hy a b hb hC⟩
  let ε := a*(p 3)/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hR : ∀ᵐ q ∂μ, q ∈ R := ae_restrict_mem (region_meas _ _ _ hC)
  have hs : ∀ᵐ q ∂μ, q ∈ KWMW272.Slab := by
    filter_upwards [ae_restrict_of_ae (s := R) Input3FiniteDimg.ae_cell] with q hq
    exact hq.2
  have geom (q : Point) (hq : q ∈ R) (t : ℝ) (ht : t ∈ ball (0:ℝ) ε) :
      a/2 < rT (move j t p) q/p 3 ∧ rT (move j t p) q/p 3 ≤ 1/64 := by
    have h : rT p q/p 3 ∈ Ioc a b := hq.1
    have hv : |t| < a*(p 3)/2 := by simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp (radius_change j t p q)
    constructor
    · apply (lt_div_iff₀ hy).mpr
      linarith [(lt_div_iff₀ hy).mp h.1]
    · apply (div_le_iff₀ hy).mpr
      nlinarith [(div_le_iff₀ hy).mp h.2,mul_le_mul_of_nonneg_right hb hy.le,mul_le_mul_of_nonneg_right hab hy.le]
  let F (t : ℝ) := physical 0 (move j t p)
  let F' (t : ℝ) (q : Point) := (p 3)⁻¹ • physical j.castSucc.succ (move j t p) q
  let M := (p 3)⁻¹ * (A*((p 3)^3)⁻¹*(a/2)^(-(4:ℝ)))
  have hdiff (q : Point) (hq : q ∈ R) (hq' : q ∈ KWMW272.Slab) (t : ℝ) (ht : t ∈ ball (0:ℝ) ε) :
      HasDerivAt (fun x => F x q) (F' t q) t := by
    have hnear := (geom q hq t ht).1
    have hr : 0 < rT (move j t p) q := by nlinarith [(lt_div_iff₀ hy).mp hnear,mul_pos (half_pos ha) hy]
    have hh := tangential_derivative (move j t p) q ⟨(move_slab _ _ _).mpr hp,hq',hr.ne'⟩ j
    have ht0 : HasDerivAt (fun x : ℝ => x-t) 1 t := (hasDerivAt_id t).sub_const _
    have Hd := hh.scomp_of_eq t ht0 (sub_self t).symm
    have Hx (x : ℝ) : move j t p + Pi.single j.castSucc (x-t) = move j x p := by
      change move j (x-t) (move j t p) = _
      rw [move_add,add_sub_cancel]
    simpa only [Function.comp_def,one_smul,Hx,move_height,F,F'] using Hd
  have hnorm (q : Point) (hq : q ∈ R) (t : ℝ) (ht : t ∈ ball (0:ℝ) ε) : ‖F' t q‖ ≤ M := by
    obtain ⟨hlo,hhi⟩ := geom q hq t ht
    have hi : j.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
    have h := point_size hA j.castSucc.succ (move j t p) q (by simpa only [move_height] using hy)
    rw [near_one hζ _ _ _ (by simpa only [move_height] using hhi),move_height] at h
    simp only [nu,if_neg hi] at h
    have hpow := Real.rpow_le_rpow_of_nonpos (half_pos ha) hlo.le (by norm_num : -(4:ℝ) ≤ 0)
    refine (norm_smul_le (p 3)⁻¹ (physical j.castSucc.succ (move j t p) q)).trans ?_
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy)]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hA.1 (by positivity)))) (inv_nonneg.mpr hy.le)
  have HF : Integrable (F 0) μ := by
    have hi := (value_absolute hζ hA p hy R (region_meas _ _ _ hC) ha.le hab (by linarith : b≤3/64) (fun _ hq _ => hq.1)).1
    refine (integrable_congr (hR.mono (fun q hq => ?_))).mp hi
    change near ζ 0 p q = physical 0 (move j 0 p) q
    rw [show move j 0 p=p by simp [move]]
    exact near_one hζ _ _ _ (by have hh : rT p q/p 3 ∈ Ioc a b := hq.1; linarith [hh.2])
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (bound := fun _ => M) hε
    (.of_forall (fun t => (measurable_physical 0 _).aestronglyMeasurable)) HF
    (measurable_const.smul (measurable_physical j.castSucc.succ _)).aestronglyMeasurable
    (hR.mono (fun q hq => hnorm q hq)) (integrable_const M)
    ((hR.and hs).mono (fun q hq => hdiff q hq.1 hq.2))
  simpa only [F,F',show move j 0 p=p by simp [move],integral_smul] using result.2

end Input3N2
