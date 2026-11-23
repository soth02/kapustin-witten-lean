import Descent365
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
namespace KWX4Membership365
open Set Filter
open scoped Topology
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWXprimeU1 KWFprime255

/-- The literal smooth defining function is no larger than height in the open slab. -/
theorem rS_le_height {y : ℝ} (hy : 0 < y) (h4 : y < 4) : rS y ≤ y := by
  by_cases h2 : y ≤ 2
  · rw [rS_lo h2]
  · have hs := Real.smoothTransition.nonneg (y - 2)
    unfold rS
    nlinarith [mul_nonneg hs (show 0 ≤ 2 * y - 4 by linarith)]

/-- Totalized ratio; all transfer statements below restrict it to positive heights. -/
noncomputable def ratio (y : ℝ) : ℝ := rS y / y

theorem ratio_bounds {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 4) :
    0 ≤ ratio y ∧ ratio y ≤ 1 := by
  refine ⟨div_nonneg (rS_pos hy.1 hy.2).le hy.1.le, ?_⟩
  exact (div_le_one hy.1).mpr (rS_le_height hy.1 hy.2)

theorem ratio_max_one {y : ℝ} (hy : 0 < y) : ratio (max y 1) = ratio y := by
  by_cases h1 : y ≤ 1
  · rw [max_eq_right h1]
    simp only [ratio, rS_lo (show (1 : ℝ) ≤ 2 by norm_num),
      rS_lo (show y ≤ 2 by linarith), div_self hy.ne']
    norm_num
  · rw [max_eq_left (le_of_not_ge h1)]

/-- A compact derivative bound proves a Lipschitz bound on the actual positive ratio.
The clamp to height 1 only avoids the totalized value at height zero. -/
theorem ratio_lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ y ∈ Ioo (0 : ℝ) 4, ∀ z ∈ Ioo (0 : ℝ) 4,
      |ratio y - ratio z| ≤ L * |y - z| := by
  have hc : ContDiffOn ℝ 1 ratio (Ioi 0) :=
    (rS_contDiff (n := 1)).contDiffOn.div contDiffOn_id (fun y hy => ne_of_gt hy)
  have hs : Icc (1 : ℝ) 4 ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le (by norm_num) hy.1
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (1 : ℝ) 4)).exists_bound_of_continuousOn
    ((hc.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hs)
  refine ⟨|B|, abs_nonneg B, fun y hy z hz => ?_⟩
  have hym : max y 1 ∈ Icc (1 : ℝ) 4 :=
    ⟨le_max_right _ _, max_le hy.2.le (by norm_num)⟩
  have hzm : max z 1 ∈ Icc (1 : ℝ) 4 :=
    ⟨le_max_right _ _, max_le hz.2.le (by norm_num)⟩
  have hd : ∀ w ∈ Icc (1 : ℝ) 4, DifferentiableAt ℝ ratio w := fun w hw =>
    (hc.contDiffAt (isOpen_Ioi.mem_nhds (hs hw))).differentiableAt le_rfl
  have h := (convex_Icc (1 : ℝ) 4).norm_image_sub_le_of_norm_deriv_le hd
    (fun w hw => (hB w hw).trans (le_abs_self B)) hzm hym
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ratio_max_one hy.1, ratio_max_one hz.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs y z 1) (abs_nonneg B))

theorem rho_to_old {C : ℝ} (hC : 0 ≤ C) {f : Point → St} (hf : RhoBound C f) :
    C0Bound 0 (1/3) C f := by
  refine ⟨hf.1, fun p hp q hq hpq => ?_⟩
  have hr := rS_pos hp.2.1 hp.2.2
  have hry := rS_le_height hp.2.1 hp.2.2
  have hpair : dist p q ≤ p 3 / 2 := by linarith
  exact (hf.2 p hp q hq hpair).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg dist_nonneg hp.2.1.le)
      (div_le_div_of_nonneg_left dist_nonneg hr hry) (by norm_num)) hC)

theorem old_mono {C D : ℝ} (hCD : C ≤ D) {f : Point → St}
    (hf : C0Bound 0 (1/3) C f) : C0Bound 0 (1/3) D f := by
  refine ⟨fun p hp => (hf.1 p hp).trans hCD, fun p hp q hq hpq => ?_⟩
  exact (hf.2 p hp q hq hpq).trans (mul_le_mul_of_nonneg_right hCD
    (Real.rpow_nonneg (div_nonneg dist_nonneg (rS_pos hp.2.1 hp.2.2).le) _))

/-- The inclusive old half-scale face is retained in this estimate. -/
theorem distance_power {p q : Point} (hp : p ∈ Q0box 0)
    (hpq : dist p q ≤ rS (p 3) / 2) :
    dist p q ≤ 4 * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
  have hr := rS_pos hp.2.1 hp.2.2
  have hr4 : rS (p 3) ≤ 4 := (rS_le_height hp.2.1 hp.2.2).trans hp.2.2.le
  let t := dist p q / rS (p 3)
  have ht0 : 0 ≤ t := div_nonneg dist_nonneg hr.le
  have ht1 : t ≤ 1 := (div_le_one hr).mpr (by linarith)
  have htp : t ≤ t ^ (1/3 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1
      (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) ≤ 1)
    simpa only [Real.rpow_one] using h
  have he : dist p q = rS (p 3) * t := by dsimp [t]; field_simp
  have hdt : dist p q ≤ 4 * t := by
    rw [he]
    exact mul_le_mul_of_nonneg_right hr4 ht0
  exact hdt.trans (mul_le_mul_of_nonneg_left htp (by norm_num))

/-- The scalar arithmetic seam of Written695 P4 (7).  It has no carrier premise. -/
theorem multiplier_scalar {C L d t A B : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hA : A ≤ C * t) (hB : B ≤ (L * d) * C) (hd : d ≤ 4 * t) :
    A + B ≤ C * (1 + 4 * L) * t := by
  calc
    A + B ≤ C * t + (L * d) * C := add_le_add hA hB
    _ ≤ C * t + (L * (4 * t)) * C :=
      add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hL) hC) _
    _ = C * (1 + 4 * L) * t := by ring

/-- Written695 P4 (7), on the literal old and corrected pair sets. -/
theorem ratio_multiplier {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hlip : ∀ y ∈ Ioo (0 : ℝ) 4, ∀ z ∈ Ioo (0 : ℝ) 4,
      |ratio y - ratio z| ≤ L * |y - z|)
    {f : Point → St} (hf : RhoBound C f) :
    C0Bound 0 (1/3) (C * (1 + 4 * L)) (fun p => ratio (p 3) • f p) := by
  have hCD : C ≤ C * (1 + 4 * L) := by nlinarith
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ratio_bounds hp.2).1]
    exact (mul_le_mul (ratio_bounds hp.2).2 (hf.1 p hp) (norm_nonneg _) zero_le_one).trans
      (by simpa only [one_mul] using hCD)
  · have hold := rho_to_old hC hf
    have hrpow : 0 ≤ (dist p q / rS (p 3)) ^ (1/3 : ℝ) :=
      Real.rpow_nonneg (div_nonneg dist_nonneg (rS_pos hp.2.1 hp.2.2).le) _
    have hdiff : |ratio (p 3) - ratio (q 3)| ≤ L * dist p q :=
      (hlip (p 3) hp.2 (q 3) hq.2).trans
        (mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist p q 3) hL)
    have hsplit : ratio (p 3) • f p - ratio (q 3) • f q =
        ratio (p 3) • (f p - f q) + (ratio (p 3) - ratio (q 3)) • f q := by
      simp only [smul_sub, sub_smul]
      abel
    rw [hsplit]
    calc
      ‖ratio (p 3) • (f p - f q) + (ratio (p 3) - ratio (q 3)) • f q‖
          ≤ ‖ratio (p 3) • (f p - f q)‖ + ‖(ratio (p 3) - ratio (q 3)) • f q‖ := norm_add_le _ _
      _ = ratio (p 3) * ‖f p - f q‖ + |ratio (p 3) - ratio (q 3)| * ‖f q‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (ratio_bounds hp.2).1]
      _ ≤ C * (1 + 4 * L) * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
          have hfirst : ratio (p 3) * ‖f p - f q‖ ≤
              C * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
            simpa only [one_mul] using
              (mul_le_mul (ratio_bounds hp.2).2 (hold.2 p hp q hq hpq)
                (norm_nonneg (f p - f q)) (zero_le_one : (0 : ℝ) ≤ 1))
          have hsecond : |ratio (p 3) - ratio (q 3)| * ‖f q‖ ≤
              (L * dist p q) * C :=
            mul_le_mul hdiff (hf.1 q hq) (norm_nonneg (f q))
              (mul_nonneg hL (dist_nonneg : 0 ≤ dist p q))
          exact multiplier_scalar hC hL hfirst hsecond (distance_power hp hpq)

theorem raw_hF (U : Point → St) : EqOn (hF 0 0 (raw U)) U (Q0box 0) := by
  intro p hp
  simpa only [hF, neg_zero, Real.rpow_zero, one_smul] using T_raw U hp

/-- Derivatives are identified only on the open cell, never through zero face assignments. -/
theorem raw_derivative (U : Point → St) (i : Fin 4) {p : Point} (hp : p ∈ Q0box 0) :
    hD 0 0 (raw U) i p = ratio (p 3) • RhoD U i p := by
  have he : hF 0 0 (raw U) =ᶠ[𝓝 p] U :=
    Filter.eventuallyEq_of_mem ((KWL0321.Q0box_open 0).mem_nhds hp) (raw_hF U)
  simp only [hD, he.fderiv_eq, RhoD, smul_smul, ratio,
    div_mul_cancel₀ _ hp.2.1.ne']

theorem raw_membership (U : Point → St) (hreg : ContDiffOn ℝ 1 U Slab)
    (hper : KWGraph545.PeriodicInterior 0 U)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ RhoBound C U ∧ ∀ i : Fin 4, RhoBound C (RhoD U i)) :
    raw U ∈ KWHmu396.HmuSub 0 0 := by
  obtain ⟨C, hC, hu, hi⟩ := hb
  obtain ⟨L, hL, hlip⟩ := ratio_lipschitz
  have hCD : C ≤ C * (1 + 4 * L) := by nlinarith
  change raw U ∈ HmuS 0 0
  refine ⟨(hreg.differentiableOn le_rfl).congr (lift_raw U hper), ?_,
    C * (1 + 4 * L), mul_nonneg hC (by linarith), ?_, fun i => ?_⟩
  · show DifferentiableOn ℝ (hF 0 0 (raw U)) (Q0box 0)
    exact ((hreg.differentiableOn le_rfl).mono Q_sub_slab).congr (raw_hF U)
  · show C0Bound 0 (1/3) (C * (1 + 4 * L)) (hF 0 0 (raw U))
    exact C0Bound_congr (raw_hF U).symm (old_mono hCD (rho_to_old hC hu))
  · show C0Bound 0 (1/3) (C * (1 + 4 * L)) (hD 0 0 (raw U) i)
    exact C0Bound_congr (fun p hp => (raw_derivative U i hp).symm)
      (ratio_multiplier hC hL hlip (hi i))

/-- The frozen X4 target, with the specified field and no added analytic premise. -/
theorem reconstruct (U : Point → St) (hreg : ContDiffOn ℝ 1 U Slab)
    (hper : KWGraph545.PeriodicInterior 0 U) (htrace : TraceBC U)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ RhoBound C U ∧ ∀ i : Fin 4, RhoBound C (RhoD U i)) :
    ∃ v : KWHmu396.HmuSub 0 0,
      EqOn (T268 0 v) U (Q0box 0) ∧ XPred (KWHmu396.mkH 0 0 v) := by
  let v : KWHmu396.HmuSub 0 0 := ⟨raw U, raw_membership U hreg hper hb⟩
  refine ⟨v, T_raw U, U, hreg, hper, ?_, hb, htrace⟩
  rw [KWHmu396.Tq_mk]
  exact (T_raw U).symm

end KWX4Membership365
