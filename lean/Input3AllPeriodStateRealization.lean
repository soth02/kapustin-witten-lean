import Input3AllPeriodStateDescent
import Membership368
import Input3AllPeriodCorrectedUniqueness

open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWXprimeU1
open KWX4Membership365 (ratio ratio_lipschitz ratio_bounds rS_le_height multiplier_scalar)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodRealization

theorem rho_to_old {k : ℕ} {C : ℝ} (hC : 0 ≤ C) {f : Point → St} (hf : Input3Period.RhoBound k C f) :
    C0Bound k (1/3) C f := by
  refine ⟨hf.1, fun p hp q hq hpq => ?_⟩
  have hr := rS_pos hp.2.1 hp.2.2
  have hry := rS_le_height hp.2.1 hp.2.2
  have hpair : dist p q ≤ p 3 / 2 := by linarith
  exact (hf.2 p hp q hq hpair).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg dist_nonneg hp.2.1.le)
      (div_le_div_of_nonneg_left dist_nonneg hr hry) (by norm_num)) hC)

theorem old_mono {k : ℕ} {C D : ℝ} (hCD : C ≤ D) {f : Point → St}
    (hf : C0Bound k (1/3) C f) : C0Bound k (1/3) D f := by
  refine ⟨fun p hp => (hf.1 p hp).trans hCD, fun p hp q hq hpq => ?_⟩
  exact (hf.2 p hp q hq hpq).trans (mul_le_mul_of_nonneg_right hCD
    (Real.rpow_nonneg (div_nonneg dist_nonneg (rS_pos hp.2.1 hp.2.2).le) _))

/-- The inclusive old half-scale face is retained in this estimate. -/
theorem distance_power {k : ℕ} {p q : Point} (hp : p ∈ Q0box k)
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

/-- Written695 P4 (7), on the literal old and corrected pair sets. -/
theorem ratio_multiplier {k : ℕ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hlip : ∀ y ∈ Ioo (0 : ℝ) 4, ∀ z ∈ Ioo (0 : ℝ) 4,
      |ratio y - ratio z| ≤ L * |y - z|)
    {f : Point → St} (hf : Input3Period.RhoBound k C f) :
    C0Bound k (1/3) (C * (1 + 4 * L)) (fun p => ratio (p 3) • f p) := by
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

theorem raw_hF (k : ℕ) (U : Point → St) : EqOn (hF k 0 (raw k U)) U (Q0box k) := by
  intro p hp
  simpa only [hF, neg_zero, Real.rpow_zero, one_smul] using T_raw k U hp

/-- Derivatives are identified only on the open cell, never through zero face assignments. -/
theorem raw_derivative {k : ℕ} (U : Point → St) (i : Fin 4) {p : Point} (hp : p ∈ Q0box k) :
    hD k 0 (raw k U) i p = ratio (p 3) • RhoD U i p := by
  have he : hF k 0 (raw k U) =ᶠ[𝓝 p] U :=
    Filter.eventuallyEq_of_mem ((KWL0321.Q0box_open k).mem_nhds hp) (raw_hF k U)
  simp only [hD, he.fderiv_eq, RhoD, smul_smul, ratio,
    div_mul_cancel₀ _ hp.2.1.ne']

theorem raw_membership {k : ℕ} (U : Point → St) (hreg : ContDiffOn ℝ 1 U Slab)
    (hper : KWGraph545.PeriodicInterior k U)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ Input3Period.RhoBound k C U ∧ ∀ i : Fin 4, Input3Period.RhoBound k C (RhoD U i)) :
    raw k U ∈ KWHmu396.HmuSub k 0 := by
  obtain ⟨C, hC, hu, hi⟩ := hb
  obtain ⟨L, hL, hlip⟩ := ratio_lipschitz
  have hCD : C ≤ C * (1 + 4 * L) := by nlinarith
  change raw k U ∈ HmuS k 0
  refine ⟨(hreg.differentiableOn le_rfl).congr (lift_raw U hper), ?_,
    C * (1 + 4 * L), mul_nonneg hC (by linarith), ?_, fun i => ?_⟩
  · show DifferentiableOn ℝ (hF k 0 (raw k U)) (Q0box k)
    exact ((hreg.differentiableOn le_rfl).mono (fun p hp => hp.2)).congr (raw_hF k U)
  · show C0Bound k (1/3) (C * (1 + 4 * L)) (hF k 0 (raw k U))
    exact C0Bound_congr (raw_hF k U).symm (old_mono hCD (rho_to_old hC hu))
  · show C0Bound k (1/3) (C * (1 + 4 * L)) (hD k 0 (raw k U) i)
    exact C0Bound_congr (fun p hp => (raw_derivative U i hp).symm)
      (ratio_multiplier hC hL hlip (hi i))

/-- The frozen X4 target, with the specified field and no added analytic premise. -/
theorem reconstruct {k : ℕ} (U : Point → St) (hreg : ContDiffOn ℝ 1 U Slab)
    (hper : KWGraph545.PeriodicInterior k U) (htrace : TraceBC U)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ Input3Period.RhoBound k C U ∧ ∀ i : Fin 4, Input3Period.RhoBound k C (RhoD U i)) :
    ∃ v : KWHmu396.HmuSub k 0,
      EqOn (T268 k v) U (Q0box k) ∧ Input3Period.XPred k (KWHmu396.mkH k 0 v) := by
  let v : KWHmu396.HmuSub k 0 := ⟨raw k U, raw_membership U hreg hper hb⟩
  refine ⟨v, T_raw k U, U, hreg, hper, ?_, hb, htrace⟩
  rw [KWHmu396.Tq_mk]
  exact (T_raw k U).symm



/-- A physical field on the original slab with the corrected boundedness and projected
trace produces a member of the original quotient-based corrected carrier. -/
theorem state {k : ℕ} (U : Point → St) (hreg : ContDiffOn ℝ 1 U Slab)
    (hper : KWGraph545.PeriodicInterior k U) (htrace : TraceBC U)
    (hb : ∃ C : ℝ, 0≤C ∧ Input3Period.RhoBound k C U ∧
      ∀ i : Fin 4, Input3Period.RhoBound k C (RhoD U i)) :
    ∃ q : Input3Period.X k, EqOn (Input3Period.Xchart k q) U (Q0box k) := by
  obtain ⟨v,hv,hm⟩ := reconstruct U hreg hper htrace hb
  exact ⟨⟨KWHmu396.mkH k 0 v,hm⟩,hv⟩

end Input3AllPeriodRealization
