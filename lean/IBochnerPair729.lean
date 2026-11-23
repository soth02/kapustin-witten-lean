import KerRealIBochner722
import XCertificate724
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
noncomputable section
namespace KWIBochnerPair729
open Set MeasureTheory Metric
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealDomain722
open scoped ContDiff InnerProductSpace RealInnerProductSpace

noncomputable def bumpField (k : Fin 8 × Fin 3) (q : Space) : V :=
  radialBump q • EuclideanSpace.single k (1 : ℝ)

theorem bumpField_support (k : Fin 8 × Fin 3) :
    tsupport (bumpField k) ⊆ closedBall northVec (1/2 : ℝ) := by
  apply closure_minimal _ isClosed_closedBall
  intro q hq
  have hb : radialBump q ≠ 0 := by
    intro hz; exact hq (by simp [bumpField, hz])
  exact ball_subset_closedBall (radialBump.support_eq ▸ hb)

theorem bumpField_isTest (k : Fin 8 × Fin 3) : IsRadialTest (bumpField k) := by
  refine ⟨radialBump.contDiff.smul contDiff_const,
    radialBump.hasCompactSupport.smul_right, ?_⟩
  intro q hq
  have hd : ‖q - northVec‖ ≤ (1/2 : ℝ) := by
    simpa [mem_closedBall, dist_eq_norm] using bumpField_support k hq
  have hc := PiLp.norm_apply_le (q - northVec) (2 : Fin 3)
  have ha : |q 2 - 1| ≤ (1/2 : ℝ) := by
    simpa [northVec, Real.norm_eq_abs] using hc.trans hd
  change 0 < q 2
  have := (abs_le.mp ha).1
  linarith

noncomputable def f : BochnerTest := ⟨bumpField (0,0), bumpField_isTest _⟩
noncomputable def g : BochnerTest := ⟨bumpField (1,1), bumpField_isTest _⟩

noncomputable def integrand (q : Space) : ℝ :=
  ⟪f.val q, KWBochnerModel721.Xop q (g.val q)⟫_ℝ

theorem controlled_entry (q : Space) (hq : 0 < q 2) :
    Xmatrix q (0,0) (1,1) = -(32/3 : ℝ) * (q 2) ^ 2 / modelQ q ^ 2 := by
  have h := KWXBoundModel724.scaled_block_0_1 q hq 0 1
  norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hy : (q 2)^2 ≠ 0 := pow_ne_zero _ hq.ne'
  have hQ : modelQ q ^ 2 ≠ 0 := pow_ne_zero _ (KWModelFieldDeriv722.modelQ_pos q hq).ne'
  apply (eq_div_iff hQ).mpr
  have hh : (q 2)^2 * (Xmatrix q (0,0) (1,1) * modelQ q ^ 2) =
      (q 2)^2 * (-(32/3 : ℝ) * (q 2)^2) := by
    nlinarith only [h]
  exact mul_left_cancel₀ hy hh

theorem integrand_formula (q : Space) (hq : 0 < q 2) :
    integrand q = -(32/3 : ℝ) * radialBump q ^ 2 * (q 2)^2 / modelQ q ^ 2 := by
  simp only [integrand, f, g, bumpField, map_smul, inner_smul_left,
    inner_smul_right, EuclideanSpace.inner_single_left,
    KWBochnerModel721.Xop_apply_single]
  rw [controlled_entry q hq]
  simp only [map_one, one_mul, starRingEnd_apply, star_trivial]
  ring

theorem integrand_zero_off (q : Space) (hq : q ∉ sourceDomain) : integrand q = 0 := by
  have hz : f.val q = 0 := by
    by_contra hn
    exact hq (f.property.2.2 (subset_closure hn))
  simp only [integrand, hz, inner_zero_left]

theorem integrand_nonpos (q : Space) : integrand q ≤ 0 := by
  by_cases hq : q ∈ sourceDomain
  · rw [integrand_formula q hq]
    have h : 0 ≤ radialBump q ^ 2 * (q 2)^2 / modelQ q ^ 2 := by positivity
    have he : -(32/3 : ℝ) * radialBump q ^ 2 * (q 2)^2 / modelQ q ^ 2 =
        -(32/3 : ℝ) * (radialBump q ^ 2 * (q 2)^2 / modelQ q ^ 2) := by ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) h
  · rw [integrand_zero_off q hq]

theorem bumpField_north (k : Fin 8 × Fin 3) :
    bumpField k northVec = EuclideanSpace.single k (1 : ℝ) := by
  have h : radialBump northVec = 1 := radialBump.one_of_mem_closedBall (by
    simp [radialBump, mem_closedBall])
  simp [bumpField, h]

theorem integrand_north : integrand northVec = -6 := by
  rw [integrand_formula northVec source_north]
  have h : radialBump northVec = 1 := radialBump.one_of_mem_closedBall (by
    simp [radialBump, mem_closedBall])
  rw [h]
  norm_num [modelQ, northVec, Fin.ext_iff]

theorem qX_pair_neg : KWKerRealDomain722.qX f g < 0 := by
  have ht := KWBochnerPairings722.Xop_test g
  have hc : Continuous integrand := f.property.1.continuous.inner ht.1.continuous
  have hs : HasCompactSupport integrand := by
    apply f.property.2.1.mono
    intro q hq hz
    exact hq (by simp only [integrand, hz, inner_zero_left])
  have hsneg : HasCompactSupport (fun q => -integrand q) := by
    apply hs.mono
    intro q hq hz
    exact hq (by simp only [hz, neg_zero])
  have hp : 0 < ∫ q, - integrand q ∂(volume : Measure Space) :=
    hc.neg.integral_pos_of_hasCompactSupport_nonneg_nonzero hsneg
      (fun q => neg_nonneg.mpr (integrand_nonpos q))
      (by rw [integrand_north]; norm_num)
  rw [integral_neg] at hp
  have he : qX f g = ∫ q, integrand q ∂(volume : Measure Space) := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero integrand_zero_off
  rw [he]
  linarith

theorem f_nonzero : f.val ≠ 0 := by
  intro h
  have hh := congrFun h northVec
  change bumpField (0,0) northVec = 0 at hh
  rw [bumpField_north] at hh
  have := congrArg (fun v : V => v (0,0)) hh
  simpa using this

theorem g_nonzero : g.val ≠ 0 := by
  intro h
  have hh := congrFun h northVec
  change bumpField (1,1) northVec = 0 at hh
  rw [bumpField_north] at hh
  have := congrArg (fun v : V => v (1,1)) hh
  simpa using this

theorem constant_nonmember (k : Fin 8 × Fin 3) :
    ¬ IsRadialTest (fun _ : Space => (EuclideanSpace.single k (1 : ℝ) : V)) := by
  intro h
  have hn : (EuclideanSpace.single k (1 : ℝ) : V) ≠ 0 := by
    intro hz
    have := congrArg (fun v : V => v k) hz
    simpa using this
  exact source_no_origin (h.2.2 (subset_closure hn))

end KWIBochnerPair729
